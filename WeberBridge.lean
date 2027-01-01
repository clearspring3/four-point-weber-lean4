module

public import WeberPack
public import Mathlib.Data.Fin.Tuple.Reflection

@[expose] public section

namespace Weber.Pack
abbrev Exp := Fin 5 → ℕ

def cross (p q : List Exp) : List Exp := p.flatMap (fun a => q.map (fun b => a+b))

theorem cross_len (p q : List Exp) : (cross p q).length = p.length*q.length := by
  induction p with
  | nil => simp [cross]
  | cons a p ih =>
    unfold cross at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    ring

theorem cross_eval {R : Type} [CommSemiring R] (p q : List Exp) (f : Exp → R)
    (h : ∀ a b, f (a+b) = f a * f b) :
    ((cross p q).map f).sum = (p.map f).sum * (q.map f).sum := by
  induction p with
  | nil => simp [cross]
  | cons a p ih =>
    unfold cross at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,ih,add_mul,List.map_map,Function.comp_def,h]
    simp only [List.sum_map_mul_left]

def Fits (d : Exp) (p : List Exp) : Prop := ∀ a ∈ p, ∀ i, a i ≤ d i

theorem cross_fit {p q : List Exp} {d e : Exp} (h : Fits d p) (g : Fits e q) :
    Fits (d+e) (cross p q) := by
  intro x hx i
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact Nat.add_le_add (h a ha i) (g b hb i)

structure Env where
  key : Exp → ℕ
  val : Exp → ℝ
  base : ℕ
  key_add : ∀ a b, key (a+b) = key a + key b
  val_add : ∀ a b, val (a+b) = val a * val b
  val_zero : val 0 = 1
  key_zero : key 0 = 0

def Env.enc (e : Env) (p : List Exp) := pack e.base (p.map e.key)

theorem Env.enc_add (e : Env) (p q : List Exp) : e.enc (p++q) = e.enc p + e.enc q := by
  simp [enc,pack]

theorem Env.enc_mul (e : Env) (p q : List Exp) : e.enc (cross p q) = e.enc p * e.enc q := by
  simp only [enc,pack,List.map_map, Function.comp_def]
  apply cross_eval
  intro a b
  rw [e.key_add,pow_add]

def Cert (e : Env) (u : ℝ) (z : ℤ) (m : ℕ) (d : Exp) : Prop :=
  ∃ p q : List Exp, p.length + q.length = m ∧ Fits d p ∧ Fits d q ∧
    u = (p.map e.val).sum - (q.map e.val).sum ∧ z = (e.enc p : ℤ) - e.enc q

variable {e : Env} {u v : ℝ} {z w : ℤ} {m n : ℕ} {d f : Exp}

theorem Cert.add (h : Cert e u z m d) (g : Cert e v w n f) :
    Cert e (u+v) (z+w) (m+n) (fun i => max (d i) (f i)) := by
  obtain ⟨p,q,r,s,t,rfl,rfl⟩ := h
  obtain ⟨a,b,r',s',t',rfl,rfl⟩ := g
  refine ⟨p++a,q++b,?_,?_,?_,?_,?_⟩
  · simp only [List.length_append]; omega
  · intro x hx i
    rcases List.mem_append.mp hx with h|h
    · exact le_max_of_le_left (s x h i)
    · exact le_max_of_le_right (s' x h i)
  · intro x hx i
    rcases List.mem_append.mp hx with h|h
    · exact le_max_of_le_left (t x h i)
    · exact le_max_of_le_right (t' x h i)
  · simp only [List.map_append,List.sum_append]; ring
  · simp only [Env.enc_add,Nat.cast_add]; ring

theorem Cert.neg (h : Cert e u z m d) : Cert e (-u) (-z) m d := by
  obtain ⟨p,q,r,s,t,rfl,rfl⟩ := h
  exact ⟨q,p,by omega,t,s,by ring,by ring⟩

theorem Cert.sub (h : Cert e u z m d) (g : Cert e v w n f) :
    Cert e (u-v) (z-w) (m+n) (fun i => max (d i) (f i)) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

theorem Fits.append {p q : List Exp} (h : Fits d p) (g : Fits d q) : Fits d (p++q) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (g x)

theorem Cert.mul (h : Cert e u z m d) (g : Cert e v w n f) :
    Cert e (u*v) (z*w) (m*n) (d+f) := by
  obtain ⟨p,q,r,s,t,rfl,rfl⟩ := h
  obtain ⟨a,b,r',s',t',rfl,rfl⟩ := g
  refine ⟨cross p a ++ cross q b,cross p b ++ cross q a,?_,
    (cross_fit s s').append (cross_fit t t'),(cross_fit s t').append (cross_fit t s'),?_,?_⟩
  · rw [← r,← r']; simp only [List.length_append,cross_len]; ring
  · simp only [List.map_append,List.sum_append,cross_eval _ _ _ e.val_add]; ring
  · simp only [Env.enc_add,Env.enc_mul,Nat.cast_add,Nat.cast_mul]; ring

theorem Cert.num (e : Env) (n : ℕ) : Cert e n n n 0 := by
  refine ⟨List.replicate n 0,[],by simp,?_,by simp [Fits],?_,?_⟩
  · intro x hx i
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact le_rfl
  · simp [e.val_zero]
  · simp [Env.enc,pack,e.key_zero]

theorem Cert.atom (e : Env) (d : Exp) : Cert e (e.val d) (↑(e.base^e.key d : ℕ)) 1 d := by
  exact ⟨[d],[],rfl,by simp [Fits],by simp [Fits],by simp,by simp [Env.enc,pack]⟩

theorem Cert.sq (h : Cert e u z m d) : Cert e (u^2) (z^2) (m*m) (d+d) := by
  rw [pow_two,pow_two]; exact h.mul h

theorem Cert.cube (h : Cert e u z m d) : Cert e (u^3) (z^3) (m*m*m) (d+d+d) := by
  rw [pow_succ,pow_succ z]; exact h.sq.mul h

def encode (A B C D : ℕ) (p : Exp) :=
  p 0 + A*(p 1 + B*(p 2 + C*(p 3 + D*p 4)))

theorem split_key (a b u v R : ℕ) (ha : a < R) (hb : b < R)
    (h : a+R*u = b+R*v) : a=b ∧ u=v := by
  have e := congrArg (fun t => t % R) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at e
  exact ⟨e,Nat.eq_of_mul_eq_mul_left (show 0 < R by omega) (by omega)⟩

theorem unique_key (A B C D : ℕ) (p q : Exp)
    (hp : p 0 < A ∧ p 1 < B ∧ p 2 < C ∧ p 3 < D)
    (hq : q 0 < A ∧ q 1 < B ∧ q 2 < C ∧ q 3 < D)
    (he : encode A B C D p = encode A B C D q) : p=q := by
  obtain ⟨e0,h⟩ := split_key _ _ _ _ _ hp.1 hq.1 he
  obtain ⟨e1,h⟩ := split_key _ _ _ _ _ hp.2.1 hq.2.1 h
  obtain ⟨e2,h⟩ := split_key _ _ _ _ _ hp.2.2.1 hq.2.2.1 h
  obtain ⟨e3,e4⟩ := split_key _ _ _ _ _ hp.2.2.2 hq.2.2.2 h
  funext i
  refine Fin.cases e0 (fun j => ?_) i
  refine Fin.cases e1 (fun j => ?_) j
  refine Fin.cases e2 (fun j => ?_) j
  refine Fin.cases e3 (fun j => ?_) j
  exact Fin.cases e4 (fun j => Fin.elim0 j) j

noncomputable def env (A B C D k : ℕ) (i j a t r : ℝ) : Env where
  key := encode A B C D
  val := fun p => i^p 0 * j^p 1 * a^p 2 * t^p 3 * r^p 4
  base := 2^(k+1)
  key_add := by intro p q; simp only [encode,Pi.add_apply]; ring
  val_add := by intro p q; simp only [Pi.add_apply,pow_add]; ring
  val_zero := by simp
  key_zero := by simp [encode]

theorem Cert.finish {A B C D k N : ℕ} {i j a t r : ℝ}
    (h : Cert (env A B C D k i j a t r) u z m d)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hm : m < 2^k)
    (hd : d 0 < A ∧ d 1 < B ∧ d 2 < C ∧ d 3 < D)
    (hn : encode A B C D d < N)
    (ho : accepts k N z = true) : 0 ≤ u := by
  obtain ⟨p,q,hpq,hp,hq,rfl,rfl⟩ := h
  have small (x : Exp) (hx : x ∈ p++q) : x 0 < A ∧ x 1 < B ∧ x 2 < C ∧ x 3 < D := by
    have he := hp.append hq x hx
    exact ⟨lt_of_le_of_lt (he 0) hd.1,lt_of_le_of_lt (he 1) hd.2.1,
      lt_of_le_of_lt (he 2) hd.2.2.1,lt_of_le_of_lt (he 3) hd.2.2.2⟩
  refine packed_signed (encode A B C D) (env A B C D k i j a t r).val k N p q
    (by omega) (by omega) ?_ ?_ (fun x hx y hy =>
      unique_key A B C D x y (small x hx) (small y hy)) ho
  · intro x hx
    have b := hq x hx
    apply lt_of_le_of_lt _ hn
    unfold encode
    exact Nat.add_le_add (b 0) (Nat.mul_le_mul_left _ (Nat.add_le_add (b 1)
      (Nat.mul_le_mul_left _ (Nat.add_le_add (b 2) (Nat.mul_le_mul_left _
        (Nat.add_le_add (b 3) (Nat.mul_le_mul_left _ (b 4))))))))
  · intro x
    dsimp [env]
    positivity
end Weber.Pack
#print axioms Weber.Pack.Cert.finish

namespace Weber.Pack
theorem var0 (A B C D k : ℕ) (i j a t r : ℝ) :
    Cert (env A B C D k i j a t r) i (2^(k+1)) 1 ![1,0,0,0,0] := by
  have h := Cert.atom (env A B C D k i j a t r) ![1,0,0,0,0]
  simpa [env,encode] using h
theorem var1 (A B C D k : ℕ) (i j a t r : ℝ) :
    Cert (env A B C D k i j a t r) j ((2^(k+1))^A) 1 ![0,1,0,0,0] := by
  have h := Cert.atom (env A B C D k i j a t r) ![0,1,0,0,0]
  simpa [env,encode] using h
theorem var2 (A B C D k : ℕ) (i j a t r : ℝ) :
    Cert (env A B C D k i j a t r) a ((2^(k+1))^(A*B)) 1 ![0,0,1,0,0] := by
  have h := Cert.atom (env A B C D k i j a t r) ![0,0,1,0,0]
  simpa [env,encode] using h
theorem var3 (A B C D k : ℕ) (i j a t r : ℝ) :
    Cert (env A B C D k i j a t r) t ((2^(k+1))^(A*(B*C))) 1 ![0,0,0,1,0] := by
  have h := Cert.atom (env A B C D k i j a t r) ![0,0,0,1,0]
  simpa [env,encode] using h
theorem var4 (A B C D k : ℕ) (i j a t r : ℝ) :
    Cert (env A B C D k i j a t r) r ((2^(k+1))^(A*(B*(C*D)))) 1 ![0,0,0,0,1] := by
  have h := Cert.atom (env A B C D k i j a t r) ![0,0,0,0,1]
  simpa [env,encode] using h
end Weber.Pack
