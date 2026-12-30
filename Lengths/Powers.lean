module
public import Lengths.Window
import Mathlib.Tactic

/-!
# Polynomially many deletions

Let a/b lie in [1−1/r, 1−1/(r+1)), with positive integers a,b,r.
Deleting at most ceil(N^(a/b)) integers gives worst shortest side r
for all sufficiently large N. We express the rounding by two inequalities.
-/

@[expose] public section
namespace ProductLengths
open Filter

variable {a b e N r : ℕ}

/-- Elementary polylogarithmic estimate, using just a binomial coefficient. -/
theorem log_growth (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (Nat.clog 2 N)^d < N := by
  filter_upwards [eventually_gt_atTop (2^(2*C*(d+1)^(d+1) + (d+1)) : ℕ)] with N h
  let k := Nat.clog 2 N
  have hk : 2*C*(d+1)^(d+1) + (d+1) < k := (Nat.lt_clog_iff_pow_lt (by decide)).mpr h
  have kp : 0 < k := by omega
  have nn : 1 < N := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) h
  have up : 2^k < 2*N := by
    have t := Nat.pow_pred_clog_lt_self 2 nn
    change 2^(k-1) < N at t
    have := Nat.mul_lt_mul_of_pos_left t (by decide : 0 < 2)
    rwa [← pow_succ', Nat.sub_add_cancel kp] at this
  apply Nat.lt_of_mul_lt_mul_left (a:=2*(d+1)^(d+1))
  calc
    _ = (2*C*(d+1)^(d+1))*k^d := by ring
    _ ≤ k*k^d := Nat.mul_le_mul_right _ (by omega)
    _ = k^(d+1) := (pow_succ' _ _).symm
    _ ≤ (d+1)^(d+1)*k.choose (d+1) := binomial_lower (by omega)
    _ ≤ (d+1)^(d+1)*2^k := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ < (d+1)^(d+1)*(2*N) := Nat.mul_lt_mul_of_pos_left up (by positivity)
    _ = _ := by ring

theorem power_margin (hi : a*(r+1) < r*b)
    (hN : 1 < N) (ep : 0 < e) (round : (e-1)^b < N^a)
    (log : (4*r)^(r*b)*(2^b)^(r+1)*(Nat.clog 2 N)^(r*b) < N) :
    e*(4*e*Nat.clog 2 N*r)^r < N^r := by
  let L := Nat.clog 2 N
  have he : e^b ≤ 2^b*N^a := by
    rcases (show 1 ≤ e from ep).eq_or_lt with h'|h'
    · subst e
      rw [one_pow]
      exact Nat.mul_pos (by positivity) (by positivity)
    calc
      _ ≤ (2*(e-1))^b := Nat.pow_le_pow_left (by omega) _
      _ = 2^b*(e-1)^b := mul_pow _ _ _
      _ ≤ 2^b*N^a := Nat.mul_le_mul_left _ round.le
  by_contra! bad
  apply (Nat.pow_le_pow_left bad b).not_gt
  calc
    _ = (4*r)^(r*b)*L^(r*b)*(e^b)^(r+1) := by
      change (e*(4*e*L*r)^r)^b = _
      rw [show 4*e*L*r = 4*r*L*e by ring, mul_pow, mul_pow, mul_pow (4*r)]
      simp only [mul_pow, pow_mul, pow_succ]
      ring
    _ ≤ (4*r)^(r*b)*L^(r*b)*(2^b*N^a)^(r+1) := by gcongr
    _ = ((4*r)^(r*b)*(2^b)^(r+1)*L^(r*b))*N^(a*(r+1)) := by
      rw [mul_pow (2^b), pow_mul N]
      ring
    _ < N*N^(a*(r+1)) := Nat.mul_lt_mul_of_pos_right log (by positivity)
    _ = N^(a*(r+1)+1) := (pow_succ' _ _).symm
    _ ≤ N^(r*b) := Nat.pow_le_pow_right (by omega) hi
    _ = (N^r)^b := pow_mul _ _ _

theorem polynomial (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (lo : (r-1)*b ≤ a*r) (hi : a*(r+1) < r*b) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, (e-1)^b < N^a → N^a ≤ e^b → Exact N e r := by
  filter_upwards [eventually_gt_atTop 4, eventually_ge_atTop ((4*r+3)^b),
    log_growth ((4*r)^(r*b)*(2^b)^(r+1)) (r*b)] with N hn hN log e round le
  have he : 4*r+3 ≤ e := (Nat.pow_le_pow_iff_left hb.ne').mp
    (hN.trans ((Nat.le_self_pow ha.ne' _).trans le))
  have low : N^(r-1) ≤ e^r := by
    apply (Nat.pow_le_pow_iff_left hb.ne').mp
    rw [← pow_mul, ← pow_mul e, Nat.mul_comm r b, pow_mul e]
    exact (Nat.pow_le_pow_right (by omega) lo).trans (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left le _)
  have wide := power_margin hi (by omega) (by omega) round log
  refine exact_window hr he ?_ low wide
  have lg : 2 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hn
  have h : 12*e ≤ 4*e*Nat.clog 2 N*r := by
    exact le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ hr)
  by_contra! ne
  exact wide.not_ge ((Nat.pow_le_pow_left (ne.le.trans h) _).trans
    (Nat.le_mul_of_pos_left _ (by omega)))

/-- The least nonnegative e with y ≤ e^b. -/
def upperRoot (y b : ℕ) (hb : 0 < b) : ℕ :=
  Nat.find (show ∃ t : ℕ, y ≤ t^b from ⟨y,Nat.le_self_pow hb.ne' _⟩)

theorem cutoff (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (lo : (r-1)*b ≤ a*r) (hi : a*(r+1) < r*b) :
    ∀ᶠ N : ℕ in atTop, Exact N (upperRoot (N^a) b hb) r := by
  filter_upwards [eventually_gt_atTop 0, polynomial ha hb hr lo hi] with N hn h
  have ex : ∃ t : ℕ, N^a ≤ t^b := ⟨_,Nat.le_self_pow hb.ne' _⟩
  have pos : 0 < Nat.find ex := by
    by_contra! he
    have hh := Nat.find_spec ex
    rw [Nat.eq_zero_of_le_zero he, zero_pow hb.ne'] at hh
    exact (pow_pos hn _).not_ge hh
  exact h _ (not_le.mp (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)))
    (Nat.find_spec ex)

end ProductLengths
