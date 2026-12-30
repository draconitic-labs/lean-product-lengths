module
public import Lengths.Scale
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Thresholds for the shortest relation

An exact answer throughout a window given entirely by N, e and r.
-/

@[expose] public section
namespace ProductLengths

variable {n r H e N : ℕ}

theorem binomial_lower (h : r ≤ n) : n^r ≤ r^r * n.choose r := by
  have step (j : ℕ) (hj : j ≤ r) :
      n^j * r.descFactorial j ≤ r^j * n.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ : n*(r-j) ≤ r*(n-j) := by
        rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm n r]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j h) _
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
      rw [mul_mul_mul_comm n, mul_mul_mul_comm r]
      exact Nat.mul_le_mul h₁ (ih (by omega))
  have p := step r le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.factorial,
    ← mul_assoc] at p
  exact Nat.le_of_mul_le_mul_right p r.factorial_pos

theorem primes_below (lo : 4 ≤ H) (hi : H ≤ N) :
    H ≤ Nat.clog 2 N * Nat.primeCounting H := by
  have lp : 0 < Real.log H := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have w := Chebyshev.pi_ge_of_four_le lo
  rw [div_le_iff₀ lp] at w
  have up : Real.log H ≤ Nat.clog 2 N * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast hi.trans (Nat.le_pow_clog (by decide : 1 < 2) N))
  have p := w.trans (mul_le_mul_of_nonneg_left up (by positivity))
  rw [← mul_assoc, mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), mul_comm] at p
  exact_mod_cast p

theorem count_window (he : 0 < e)
    (hs : N ≤ 4*e*H) (hp : H ≤ Nat.clog 2 N * Nat.primeCounting H)
    (wide : e*(4*e*Nat.clog 2 N*r)^r < N^r) :
    e < (Nat.primeCounting H).choose r := by
  let A := 4*e*Nat.clog 2 N
  let k := Nat.primeCounting H
  have hn : N ≤ A*k := by
    unfold A k
    rw [mul_assoc (4*e)]
    exact hs.trans (Nat.mul_le_mul_left _ hp)
  have hkr : r ≤ k := by
    by_contra! hh
    have h₁ := Nat.pow_le_pow_left (hn.trans (Nat.mul_le_mul_left A hh.le)) r
    exact wide.not_ge (h₁.trans (Nat.le_mul_of_pos_left _ he))
  have p : e*(A*r)^r < k.choose r*(A*r)^r := calc
    _ < N^r := wide
    _ ≤ (A*k)^r := Nat.pow_le_pow_left hn _
    _ = A^r*k^r := mul_pow _ _ _
    _ ≤ A^r*(r^r*k.choose r) := Nat.mul_le_mul_left _ (binomial_lower hkr)
    _ = _ := by rw [mul_pow]; ring
  exact Nat.lt_of_mul_lt_mul_right p

theorem exact_window (hr : 0 < r) (he : 4*r+3 ≤ e) (hN : 12*e ≤ N)
    (low : N^(r-1) ≤ e^r)
    (wide : e*(4*e*Nat.clog 2 N*r)^r < N^r) : Exact N e r := by
  let H := N/(3*e)
  have lo : 4 ≤ H := (Nat.le_div_iff_mul_le (by omega : 0 < 3*e)).mpr (by omega)
  have hi : H ≤ N := Nat.div_le_self _ _
  have hn : H*(3*e) ≤ N := Nat.div_mul_le_self N _
  have hs : N ≤ 4*e*H := by
    have up : N < (H+1)*(3*e) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*e)).mp (by
      change H < H+1
      omega)
    nlinarith
  have he' : 0 < e := by omega
  have en : e ≤ N := by omega
  have pow : H^r ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos he' r)
    calc
      _ = (H*e)^r := (mul_pow _ _ _).symm
      _ ≤ N^r := Nat.pow_le_pow_left ((Nat.mul_le_mul_left H (by omega : e ≤ 3*e)).trans hn) _
      _ = N*N^(r-1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
      _ ≤ N*e^r := Nat.mul_le_mul_left _ low
  have upper := count_window he' hs (primes_below lo hi) wide
  have size : H*(2*e+4*r+3) ≤ N := (Nat.mul_le_mul_left _ (by omega)).trans hn
  have eq := Nat.sub_add_cancel hr
  unfold Exact
  simpa only [eq] using sharp (r:=r-1) (H:=H) he' en
    (by rwa [eq]) (by rwa [eq]) (by rwa [eq]) (by rwa [eq])

end ProductLengths
