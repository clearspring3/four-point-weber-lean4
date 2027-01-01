module

public import WeberBridge

@[expose] public section

namespace Weber.Pack

inductive HP where
  | n (v : ℕ)
  | i (x y : HP)
  | j (x y : HP)
  | a (x y : HP)
  | t (x y : HP)
  | r (x y : HP)

namespace HP
def eval {R : Type} [CommRing R] (i j a t r : R) : HP → R
  | .n v => v
  | .i x y => eval i j a t r x + i * eval i j a t r y
  | .j x y => eval i j a t r x + j * eval i j a t r y
  | .a x y => eval i j a t r x + a * eval i j a t r y
  | .t x y => eval i j a t r x + t * eval i j a t r y
  | .r x y => eval i j a t r x + r * eval i j a t r y

def mass : HP → ℕ
  | .n v => v
  | .i x y => mass x + 1 * mass y
  | .j x y => mass x + 1 * mass y
  | .a x y => mass x + 1 * mass y
  | .t x y => mass x + 1 * mass y
  | .r x y => mass x + 1 * mass y

def deg : HP → Exp
  | .n _ => 0
  | .i x y => fun b => max (deg x b) ((![1,0,0,0,0] + deg y : Exp) b)
  | .j x y => fun b => max (deg x b) ((![0,1,0,0,0] + deg y : Exp) b)
  | .a x y => fun b => max (deg x b) ((![0,0,1,0,0] + deg y : Exp) b)
  | .t x y => fun b => max (deg x b) ((![0,0,0,1,0] + deg y : Exp) b)
  | .r x y => fun b => max (deg x b) ((![0,0,0,0,1] + deg y : Exp) b)

theorem cert (p : HP) (A B C D k : ℕ) (i j a t r : ℝ) :
    Cert (env A B C D k i j a t r) (eval i j a t r p)
      (eval (2^(k+1) : ℤ) ((2^(k+1))^A) ((2^(k+1))^(A*B))
        ((2^(k+1))^(A*(B*C))) ((2^(k+1))^(A*(B*(C*D)))) p)
      p.mass p.deg := by
  induction p with
  | n v => exact Cert.num _ v
  | i _ _ h g => exact h.add ((var0 A B C D k i j a t r).mul g)
  | j _ _ h g => exact h.add ((var1 A B C D k i j a t r).mul g)
  | a _ _ h g => exact h.add ((var2 A B C D k i j a t r).mul g)
  | t _ _ h g => exact h.add ((var3 A B C D k i j a t r).mul g)
  | r _ _ h g => exact h.add ((var4 A B C D k i j a t r).mul g)

theorem pos (p : HP) (i j a t r : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 ≤ r) : 0 ≤ eval i j a t r p := by
  induction p <;> rw [eval] <;> positivity
end HP
end Weber.Pack
#print axioms Weber.Pack.HP.cert
