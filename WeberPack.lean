module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
namespace Weber.Pack

def mask (k n : ℕ) := ((2^(k+1))^n-1)/((2^(k+1))-1)*2^k

theorem mask_step (k n : ℕ) :
    mask k (n+1) = 2^k + 2^(k+1)*mask k n := by
  let B := 2^(k+1)
  have hb : 1 < B := by unfold B; exact Nat.one_lt_two_pow (by omega)
  have hs (i : ℕ) : B^i-1 = (B-1)*((B^i-1)/(B-1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hid : B^(i+1)-1 = (B-1)*(1+B*((B^i-1)/(B-1))) := by
        rw [mul_add,mul_one,mul_left_comm, ← ih,pow_succ]
        have := Nat.one_le_pow i B (by omega)
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm (B^i) B]
        have := Nat.mul_le_mul_left B this
        omega
      conv_rhs => rw [hid]
      rw [Nat.mul_div_cancel_left _ (by omega), hid]
  have h := hs n
  have he : (B^(n+1)-1)/(B-1) = 1+B*((B^n-1)/(B-1)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < B-1 by omega)
    rw [← hs,mul_add,mul_one,mul_left_comm,← h,pow_succ]
    have := Nat.one_le_pow n B (by omega)
    rw [Nat.mul_sub_left_distrib, mul_one, mul_comm (B^n) B]
    have := Nat.mul_le_mul_left B this
    omega
  unfold mask
  change (B^(n+1)-1)/(B-1)*2^k = _
  rw [he,add_mul,one_mul,mul_assoc]
  
theorem mask_bit (k n i : ℕ) (hi : i < n) :
    (mask k n).testBit (k+(k+1)*i) = true := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mask_step, Nat.mul_zero, Nat.add_zero, Nat.testBit_eq_decide_div_mod_eq,
        ← Nat.mod_mul_right_div_self, ← pow_succ, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos k; omega),
        Nat.add_zero, Nat.div_self (Nat.two_pow_pos _)]
      rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mask_step, Nat.mul_succ, ← Nat.add_assoc, ← Nat.testBit_div_two_pow,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos k; omega), Nat.zero_add]
      exact ih n (by omega)

theorem no_borrow (p q k n i : ℕ) (hi : i < n) (hp : q ≤ p)
    (h : (p-q) &&& mask k n = 0)
    (hq : q % ((2^(k+1))^(i+1)) < 2^(k+(k+1)*i)) :
    q % ((2^(k+1))^(i+1)) ≤ p % ((2^(k+1))^(i+1)) := by
  let j := k+(k+1)*i
  have he : (2^(k+1))^(i+1) = 2^j*2 := by
    rw [← pow_mul,← pow_succ]
    unfold j
    congr 1
    ring
  rw [he] at hq ⊢
  have hd : (p-q).testBit j = false := by
    have hh := congrArg (fun v => Nat.testBit v j) h
    simp only [Nat.testBit_and,show (mask k n).testBit j = true from mask_bit k n i hi,
      Bool.and_true, Nat.zero_testBit] at hh
    exact hh
  rw [Nat.testBit_eq_decide_div_mod_eq,← Nat.mod_mul_right_div_self,
    decide_eq_false_iff_not] at hd
  have hu : (p-q) % (2^j*2) < 2^j := by
    have hv := Nat.mod_lt (p-q) (show 0 < 2^j*2 by positivity)
    by_contra! hbad
    exact hd (Nat.div_eq_of_lt_le (by simpa using hbad) (by simpa [mul_comm] using hv))
  have hh : p = q+(p-q) := (Nat.add_sub_of_le hp).symm
  conv_rhs => rw [hh,Nat.add_mod,Nat.mod_eq_of_lt (by change _ < 2^j at hq; omega)]
  omega

def pack (B : ℕ) (l : List ℕ) := (l.map (fun e => B^e)).sum


theorem rem_bound (B i : ℕ) (l : List ℕ) (hb : 1 < B) :
    pack B l % B^(i+1) ≤ l.length * B^i := by
  induction l with
  | nil => simp [pack]
  | cons a t ih =>
    have hp : pack B (a::t) = B^a+pack B t := by simp [pack]
    have h : B^a % B^(i+1) ≤ B^i := by
      rcases le_or_gt a i with ha|ha
      · exact (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by omega) ha)
      · rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow B ha)]
        omega
    rw [hp,Nat.add_mod,List.length_cons,Nat.succ_mul]
    exact (Nat.mod_le _ _).trans (by omega)

theorem digit (B i : ℕ) (l : List ℕ) (hb : 1 < B) (hl : l.length < B) :
    pack B l % B^(i+1) / B^i = l.count i := by
  induction l with
  | nil => simp [pack]
  | cons a t ih =>
    rw [List.length_cons] at hl
    have hi := ih (by omega)
    have hp : pack B (a::t) = B^a+pack B t := by simp [pack]
    have hlt : t.length*B^i+B^i < B^(i+1) := by
      rw [← Nat.succ_mul,pow_succ,mul_comm (B^i)]
      exact Nat.mul_lt_mul_of_pos_right hl (by positivity)
    have hbound := rem_bound B i t hb
    rw [hp,Nat.add_mod,List.count_cons]
    rcases lt_trichotomy a i with ha|ha|ha
    · have hd := Nat.pow_le_pow_right (show 0 < B by omega) ha.le
      rw [Nat.mod_eq_of_lt (show B^a < B^(i+1) by omega), Nat.mod_eq_of_lt (by omega)]
      have hlow : B^a + pack B t % B^(i+1) % B^i < B^i := by
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow B (Nat.le_succ i))]
        cases i with
        | zero => omega
        | succ j =>
          have h := rem_bound B j t hb
          have hh := Nat.pow_le_pow_right (show 0 < B by omega) (show a ≤ j by omega)
          have hh' := Nat.mul_lt_mul_of_pos_right hl (show 0 < B^j by positivity)
          rw [Nat.succ_mul] at hh'
          conv_rhs => rw [pow_succ,mul_comm (B^j)]
          omega
      have hc := Nat.mod_add_div (pack B t % B^(i+1)) (B^i)
      conv_lhs => rw [← hc, ← add_assoc, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hlow,zero_add]
      simpa [ha.ne] using hi
    · subst a
      rw [Nat.mod_eq_of_lt (show B^i < B^(i+1) by omega), Nat.mod_eq_of_lt (by omega),
        Nat.add_comm, Nat.add_div_right _ (by positivity), hi]
      simp
    · rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow B ha), zero_add, Nat.mod_mod]
      simpa [ha.ne'] using hi

theorem compare_coeffs (k n : ℕ) (p q : List ℕ)
    (hp : p.length < 2^k) (hq : q.length < 2^k)
    (hn : ∀ i ∈ q, i < n)
    (hle : pack (2^(k+1)) q ≤ pack (2^(k+1)) p)
    (hm : (pack (2^(k+1)) p-pack (2^(k+1)) q) &&& mask k n = 0) :
    ∀ i, q.count i ≤ p.count i := by
  intro i
  by_cases hi : i ∈ q
  · have hb := Nat.one_lt_two_pow (show k+1 ≠ 0 by omega)
    have h0 := rem_bound _ i q hb
    have he : 2^(k+(k+1)*i) = 2^k*(2^(k+1))^i := by rw [pow_add,pow_mul]
    have hh := no_borrow _ _ _ _ _ (hn i hi) hle hm
      (by rw [he]; exact lt_of_le_of_lt h0 (Nat.mul_lt_mul_of_pos_right hq (by positivity)))
    have h' : _ / (2^(k+1))^i ≤ _ / (2^(k+1))^i := Nat.div_le_div_right hh
    have hk : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rwa [digit _ _ _ hb (hq.trans_le hk),digit _ _ _ hb (hp.trans_le hk)] at h'
  · rw [List.count_eq_zero_of_not_mem hi]; exact Nat.zero_le _


theorem packed_nonneg (k n : ℕ) (p q : List ℕ)
    (hp : p.length < 2^k) (hq : q.length < 2^k)
    (hn : ∀ i ∈ q, i < n)
    (hle : pack (2^(k+1)) q ≤ pack (2^(k+1)) p)
    (hm : (pack (2^(k+1)) p-pack (2^(k+1)) q) &&& mask k n = 0)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ (p.map f).sum - (q.map f).sum := by
  have h := compare_coeffs k n p q hp hq hn hle hm
  obtain ⟨l,hl,hq'⟩ := List.subperm_iff.mp (List.subperm_ext_iff.mpr
    (show ∀ i ∈ q, q.count i ≤ p.count i from fun i _ => h i))
  rw [← (hl.map f).sum_eq, sub_nonneg]
  clear h hn hle hm hl hp hq
  induction hq' with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.map_cons,List.sum_cons]; exact ih.trans (le_add_of_nonneg_left (hf a))
  | cons_cons a _ ih => simp only [List.map_cons,List.sum_cons]; exact add_le_add le_rfl ih
#print axioms packed_nonneg

end Weber.Pack
namespace Weber.Pack

def accepts (k n : ℕ) (v : ℤ) : Bool :=
  decide (0 ≤ v) && (v.toNat &&& mask k n == 0)

theorem packed_signed {α : Type} (key : α → ℕ) (value : α → ℝ)
    (k n : ℕ) (P Q : List α)
    (hp : P.length < 2^k) (hq : Q.length < 2^k)
    (hn : ∀ i ∈ Q, key i < n)
    (hv : ∀ i, 0 ≤ value i)
    (uniq : ∀ i ∈ P ++ Q, ∀ j ∈ P ++ Q, key i = key j → i = j)
    (ok : accepts k n ((pack (2^(k+1)) (P.map key) : ℤ) -
      pack (2^(k+1)) (Q.map key)) = true) :
    0 ≤ (P.map value).sum - (Q.map value).sum := by
  classical
  let InRange (z : ℕ) := ∃ i ∈ P ++ Q, key i = z
  let f (z : ℕ) := if h : InRange z then value (Classical.choose h) else 0
  have hf (z) : 0 ≤ f z := by
    unfold f
    split
    · exact hv _
    · exact le_rfl
  have eq (i) (hi : i ∈ P ++ Q) : f (key i) = value i := by
    have h : InRange (key i) := ⟨i,hi,rfl⟩
    unfold f
    rw [dite_eq_left h,uniq _ (Classical.choose_spec h).1 i hi (Classical.choose_spec h).2]
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  have h := packed_nonneg k n (P.map key) (Q.map key) (by simpa) (by simpa)
    (by intro i hi; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi; exact hn j hj)
    (by omega) (by
      have e (a b : ℕ) : ((a:ℤ)-b).toNat = a-b := by omega
      have h := ok.2
      rw [e] at h
      exact h) f hf
  rw [List.map_map, List.map_map] at h
  have eP : P.map (f ∘ key) = P.map value :=
    List.map_congr_left (fun i hi => eq i (List.mem_append.mpr (.inl hi)))
  have eQ : Q.map (f ∘ key) = Q.map value :=
    List.map_congr_left (fun i hi => eq i (List.mem_append.mpr (.inr hi)))
  rwa [eP,eQ] at h
end Weber.Pack
