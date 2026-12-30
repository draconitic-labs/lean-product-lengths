module
public import Lengths.Finite
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Realizing every possible minimum

At each prescribed length r ≥ 2, there are arbitrarily large
intervals with an explicit deletion limit giving exactly r.
-/

@[expose] public section
namespace ProductLengths
open Finset

/-- For r positive, the short side of an identity can always be taken
equal to r, and for some sets this cannot be improved. -/
def Exact (N e r : ℕ) : Prop :=
  (∀ A ⊆ Icc 1 N, (Icc 1 N \ A).card ≤ e → AtLength A r) ∧
  ∃ A ⊆ Icc 1 N, (Icc 1 N \ A).card ≤ e ∧ ¬Identity A (r-1)

variable {m r n H e N : ℕ}

theorem prime_count (hm : 2 ≤ m) :
    2^m ≤ m * Nat.primeCounting (2^m) := by
  have hp : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h := Chebyshev.pi_ge_of_four_le hp
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at h
  rw [Real.log_pow, div_le_iff₀ (by positivity), ← mul_assoc, mul_le_mul_iff_left₀ l,
    mul_comm] at h
  exact_mod_cast h

theorem exact_dyadic (hm : 2 ≤ m) (he : 0 < e) (heN : e ≤ N)
    (hpow : (2^m)^(r+1) ≤ N) (size : 2^m*(2*e+4*(r+1)+3) ≤ N)
    (many : e < (2^m / m).choose (r+1)) (low : N^r ≤ e^(r+1)) :
    Exact N e (r+1) := by
  have div : 2^m / m ≤ Nat.primeCounting (2^m) := by
    have h : 2^m / m ≤ m * Nat.primeCounting (2^m) / m := Nat.div_le_div_right (prime_count hm)
    rwa [Nat.mul_div_cancel_left _ (by omega : 0 < m)] at h
  exact sharp he heN hpow size (many.trans_le (Nat.choose_le_choose _ div)) low

theorem billion : Exact 1000000000 50000 2 :=
  exact_dyadic (m:=13) (r:=1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by norm_num [Nat.choose_two_right]) (by decide)

/-- A quantitative form of the lower bound on the number of subsets.
If H ≤ mn, the binomial coefficient is large once H dominates (6mr)^r. -/
theorem many_subsets (hm : 0 < m) (hr : 0 < r) (count : H ≤ m*n)
    (high : (6*m*r)^r < H) : (3*H)^(r-1) < n.choose r := by
  have h₀ : 6*m*r < H := lt_of_le_of_lt (Nat.le_self_pow (by omega) _) high
  have h₁ : 2*r ≤ n := Nat.le_of_mul_le_mul_left (by nlinarith) hm
  have h₂ : H ≤ (n+1-r)*(2*m) :=
    count.trans <| by rw [← mul_assoc, mul_comm m n]; exact Nat.mul_le_mul_right m (by omega)
  have hp : 0 < H := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=r.factorial)
  apply Nat.lt_of_mul_lt_mul_left (a:=(2*m)^r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ (2*m)^r * (r^r * (3*H)^(r-1)) := by gcongr; exact Nat.factorial_le_pow r
    _ ≤ (6*m*r)^r * H^(r-1) := by
      rw [mul_pow 3, ← mul_assoc (r^r), ← mul_assoc]
      have h := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le r 1)
      refine Nat.mul_le_mul_right _ ?_
      rw [show 6*m*r = (2*m)*(r*3) by ring, mul_pow (2*m), mul_pow r]
      gcongr
    _ < H * H^(r-1) := Nat.mul_lt_mul_of_pos_right high (by positivity)
    _ = H^r := by rw [← pow_succ', Nat.sub_add_cancel hr]
    _ ≤ ((n+1-r)*(2*m))^r := Nat.pow_le_pow_left h₂ r
    _ ≤ _ := by
      rw [mul_pow, mul_comm]
      exact Nat.mul_le_mul_left _ (n.pow_sub_le_descFactorial r)

def holes (H r : ℕ) := (3*H)^(r-1)
def endpoint (H r : ℕ) := H*(2*holes H r+4*r+3)

theorem exact_scale (hm : 2 ≤ m) (hr : 2 ≤ r)
    (high : (6*m*r)^r < 2^m) :
    Exact (endpoint (2^m) r) (holes (2^m) r) r := by
  let H := 2^m
  let E := holes H r
  have hH : 0 < H := by unfold H; positivity
  have hE : 0 < E := pow_pos (by omega : 0 < 3*H) _
  have he : 4*r+3 ≤ E := by
    have : 6*m*r < H := lt_of_le_of_lt (Nat.le_self_pow (by omega) _) high
    exact le_trans (by nlinarith : 4*r+3 ≤ 3*H) (Nat.le_self_pow (by omega) _)
  have en : E ≤ endpoint H r :=
    le_trans (by omega : E ≤ 2*E+4*r+3) (Nat.le_mul_of_pos_left _ hH)
  have hp : H^r ≤ endpoint H r := by
    calc
      H^r = H*H^(r-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      _ ≤ H*E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ (by change E ≤ 2*E+4*r+3; omega)
  have low : (endpoint H r)^(r-1) ≤ E^r := by
    calc
      _ ≤ ((3*H)*E)^(r-1) := by
        apply Nat.pow_le_pow_left
        change H*(2*E+4*r+3) ≤ 3*H*E
        nlinarith
      _ = E * E^(r-1) := mul_pow _ _ _
      _ = E^r := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have many : E < (Nat.primeCounting H).choose r :=
    many_subsets (by omega) (by omega) (prime_count hm) high
  have size : H*(2*E+4*r+3) ≤ endpoint H r := le_rfl
  have eq : r-1+1 = r := by omega
  unfold Exact
  simpa only [eq] using sharp (r:=r-1) (H:=H) hE en
    (by rwa [eq]) (by rwa [eq]) (by rwa [eq]) (by rwa [eq])

theorem scale_bound {x : ℕ} (hr : 2 ≤ r) (hx : r ≤ x) :
    (6*(8*r*x)*r)^r < 2^(8*r*x) := by
  have b : 6*(8*r*x)*r < 2^(8*x) := by
    calc
      6*(8*r*x)*r = 48*r*r*x := by ring
      _ < 64*(2^x)*(2^x)*(2^x) := by
        have h : r ≤ 2^x := hx.trans x.lt_two_pow_self.le
        have h' := x.lt_two_pow_self
        gcongr <;> omega
      _ = 2^(6+x+x+x) := by rw [pow_add,pow_add,pow_add]; norm_num
      _ ≤ 2^(8*x) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ < (2^(8*x))^r := Nat.pow_lt_pow_left b (by omega)
    _ = _ := by rw [← pow_mul, mul_right_comm 8 x r]

/-- Each length r ≥ 2 is attained as a sharp cutoff at unbounded sizes. -/
theorem arbitrarily_large (hr : 2 ≤ r) (B : ℕ) :
    ∃ N e, B < N ∧ Exact N e r := by
  let x := max r B
  have hx : r ≤ x := le_max_left _ _
  have hs : x ≤ 8*r*x := Nat.le_mul_of_pos_left _ (by omega)
  let H := 2^(8*r*x)
  have hH : B < H := (le_max_right r B).trans_lt (x.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) hs))
  exact ⟨endpoint H r, holes H r, hH.trans_le (Nat.le_mul_of_pos_right _ (by omega)),
    exact_scale (by omega) hr (scale_bound hr hx)⟩

end ProductLengths
