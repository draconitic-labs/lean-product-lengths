module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A bound for missing multiples

For a fixed scale S and divisor d, take T = S / d and take E to be
the multipliers t at that scale with dt missing.
-/

@[expose] public section
noncomputable section
namespace ProductLengths

open Finset

def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1:ℝ)/p
def divides (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def hits (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, divides p n

variable {T a b : ℝ} {E P : Finset ℕ}

theorem count_multiples (hT : 0 < T)
    (h : ∀ n ∈ E, 0 < n ∧ (n:ℝ) ≤ T) (p : ℕ) :
    (∑ n ∈ E, divides p n) ≤ T / p := by
  simp only [divides,sum_boole]
  have sub : E.filter (p ∣ ·) ⊆
      (range (⌊T⌋₊+1)).filter (fun n => n ≠ 0 ∧ p ∣ n) := by
    intro n hn
    obtain ⟨en,pn⟩ := mem_filter.mp hn
    obtain ⟨np,nt⟩ := h n en
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor nt)),np.ne',pn⟩
  have c := card_le_card sub
  rw [Nat.card_multiples'] at c
  exact (Nat.cast_le.mpr c).trans
    (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hT.le) (by positivity)))

theorem collision (hT : 0 < T) (h : ∀ n ∈ E, 0 < n ∧ (n:ℝ) ≤ T)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ E, divides p n * divides q n) ≤
      (if p=q then T/p else 0) + T*(1/p)*(1/q) := by
  by_cases eq : p=q
  · subst q
    rw [ite_eq_left rfl]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans (sum_le_sum (g:=fun n => divides p n) ?_) (count_multiples hT h p)
    intro i _
    unfold divides
    split <;> simp
  · rw [ite_eq_right eq, zero_add, show T*(1/(p:ℝ))*(1/q) = T/↑(p*q) by
          rw [Nat.cast_mul]; ring]
    refine le_trans (sum_le_sum (g:=fun n => divides (p*q) n) ?_)
      (count_multiples hT h _)
    intro i _
    have g : p ∣ i → q ∣ i → p*q ∣ i :=
      (Nat.coprime_primes hp hq |>.mpr eq).mul_dvd_of_dvd_of_dvd
    unfold divides
    split_ifs <;> norm_num
    grind

theorem second_moment (hT : 0 < T) (h : ∀ n ∈ E, 0 < n ∧ (n:ℝ) ≤ T)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    (∑ n ∈ E, hits P n ^ 2) ≤ T * (mass P + mass P ^ 2) := by
  unfold hits
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p=q then T/p else 0) + T*(1/p)*(1/q)) := by
      refine sum_le_sum fun p mp => ?_
      rw [sum_comm]
      exact sum_le_sum fun q mq => collision hT h (hp p mp) (hp q mq)
    _ = _ := by
      simp only [sum_add_distrib]
      have diag (p : ℕ) (mp : p ∈ P) :
          (∑ q ∈ P, if p=q then T/(p:ℝ) else 0) = T * (1/(p:ℝ)) := by
        simp [mp,div_eq_mul_inv]
      rw [sum_congr rfl diag]
      simp only [← mul_sum,← sum_mul,mass]
      ring

theorem exceptional_primes (hT : 0 < T) (h : ∀ n ∈ E, 0 < n ∧ (n:ℝ) ≤ T)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a < b^2) (hc : (E.card:ℝ) ≤ a*T)
    (hbad : ∀ p ∈ P, b*T*(1/(p:ℝ)) ≤ (E.filter (p ∣ ·)).card) :
    mass P ≤ a/(b^2-a) := by
  have W : 0 ≤ mass P := by unfold mass; positivity
  rcases W.eq_or_lt with e|e
  · rw [← e]
    exact div_nonneg ha (by linarith)
  have h1 : b*T*mass P ≤ ∑ n ∈ E, hits P n := by
    unfold hits mass
    rw [sum_comm, mul_sum]
    simpa only [divides,sum_boole] using sum_le_sum hbad
  have cs := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (hits P)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have h2 : (b*T*mass P)^2 ≤ a*T*(T*(mass P + mass P^2)) :=
    (pow_le_pow_left₀ (by positivity) h1 _).trans <|
      cs.trans <| mul_le_mul hc (second_moment hT h hp) (by positivity) (by positivity)
  rw [le_div_iff₀ (by linarith)]
  apply le_of_mul_le_mul_right _ (show 0 < T^2*mass P by positivity)
  nlinarith only [h2]

end ProductLengths
