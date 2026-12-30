module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Keeping the remainder in a sequence of product exchanges

The invariant at a stage is the product of the remaining labels times x / y.
A large step reduces it by a factor at least H. Feeding a label into the
numerator is free. One small step at the end suffices.
-/

@[expose] public section

namespace ProductLengths
open Finset

variable {A : Finset ℕ} {B H L x y k m n : ℕ}

/-- A stock of exchanges that can avoid any B forbidden entries. -/
def Fresh (A : Finset ℕ) (B x y : ℕ) : Prop :=
  ∀ F : Finset ℕ, F.card ≤ B → ∃ a ∈ A, ∃ b ∈ A,
    b < a ∧ a ∉ F ∧ b ∉ F ∧ y * a = x * b

/-- A supply of more than twice B different multipliers suffices. -/
theorem fresh_of_many (h : 0 < y) (hy : y < x) (T : Finset ℕ)
    (ht : 2 * B < T.card)
    (ha : ∀ t ∈ T, 0 < t ∧ x*t ∈ A ∧ y*t ∈ A) : Fresh A B x y := by
  intro F hF
  let J := fun d : ℕ => T.filter (fun t => d*t ∈ F)
  have size (d : ℕ) (hd : 0 < d) : (J d).card ≤ B := by
    refine le_trans (card_le_card_of_injOn (fun t => d*t) ?_ ?_) hF
    · intro t ht'
      exact (mem_filter.mp ht').2
    · intro t _ s _ e
      exact Nat.eq_of_mul_eq_mul_left hd e
  have ne : ¬ T ⊆ J x ∪ J y := by
    intro hs
    have := (card_le_card hs).trans (card_union_le _ _)
    have := size x (by omega)
    have := size y h
    omega
  obtain ⟨t,ht',hd⟩ := not_subset.mp ne
  obtain ⟨hp,hu,hv⟩ := ha t ht'
  simp [J,ht'] at hd
  exact ⟨_,hu,_,hv,Nat.mul_lt_mul_of_pos_right hy hp,hd.1,hd.2,by ring⟩

/-- x/y is a product of exactly k available ratios. Denominators
and the intermediate multiplier in the equality are kept explicit. -/
inductive Chain (A : Finset ℕ) (B : ℕ) : ℕ → ℕ → ℕ → Prop
  | done (x : ℕ) : Chain A B x x 0
  | step {x y u v k : ℕ} (hu : 0 < u)
      (pair : Fresh A B (x*u) (y*v)) (rest : Chain A B v u k) :
      Chain A B x y (k+1)

def Within (A : Finset ℕ) (B x y k : ℕ) : Prop :=
  ∃ j ≤ k, Chain A B x y j

theorem Within.step {u v : ℕ} (hu : 0 < u)
    (pair : Fresh A B (x*u) (y*v)) (rest : Within A B v u k) :
    Within A B x y (k+1) := by
  obtain ⟨j,hj,h⟩ := rest
  exact ⟨j+1,Nat.succ_le_succ hj,.step hu pair h⟩

theorem finish {x y : ℕ} (k : ℕ) (pair : Fresh A B x y) :
    Within A B x y (k+1) :=
  ⟨1,by omega,.step (u:=1) (v:=1) (by decide) (by simpa using pair) (.done _)⟩

theorem realize (hc : Chain A B x y k) (F : Finset ℕ) (hf : F.card + 2*k ≤ B) :
    ∃ U V : Finset ℕ, U ⊆ A ∧ V ⊆ A ∧ Disjoint U F ∧ Disjoint V F ∧
      Disjoint U V ∧ U.card = V.card ∧ U.card = k ∧
      y * U.prod id = x * V.prod id := by
  induction hc generalizing F with
  | done => exact ⟨∅,∅,by simp⟩
  | @step x y u v k hu pair _ ih =>
    obtain ⟨a,ha,b,hb,hba,haf,hbf,he⟩ := pair F (by omega)
    obtain ⟨U,V,hU,hV,huF,hvF,hd,eq,le,ee⟩ :=
      ih (insert a (insert b F)) (by
        have := card_insert_le a (insert b F)
        have := card_insert_le b F
        omega)
    simp only [disjoint_insert_right] at huF hvF
    refine ⟨insert a U,insert b V,insert_subset ha hU,insert_subset hb hV,
      disjoint_insert_left.mpr ⟨haf,huF.2.2⟩,disjoint_insert_left.mpr ⟨hbf,hvF.2.2⟩,
      ?_,?_,?_,?_⟩
    · exact disjoint_insert_left.mpr
        ⟨by simp [ne_of_gt hba,hvF.1],disjoint_insert_right.mpr ⟨huF.2.1,hd⟩⟩
    · rw [card_insert_of_notMem huF.1,card_insert_of_notMem hvF.2.1,eq]
    · rw [card_insert_of_notMem huF.1]
      omega
    · rw [prod_insert huF.1,prod_insert hvF.2.1,id_eq,id_eq]
      apply Nat.eq_of_mul_eq_mul_left hu
      calc
        _ = y*a*(u*U.prod id) := by ring
        _ = (y*v*a)*V.prod id := by rw [ee]; ring
        _ = _ := by rw [he]; ring

/-- The unused ratio and the unconsumed labels. The rules may refer
to the next unused prime when choosing the new numerator. -/
structure Rules (A : Finset ℕ) (B H L : ℕ) where
  state : ℕ → ℕ → List ℕ → Prop
  valid : ∀ {x y s}, state x y s → 0 < y ∧ y ≤ x ∧ 0 < s.prod
  feed : ∀ {x y p s}, state x y (p::s) → x < L*y → state (x*p) y s
  terminal : ∀ {x y}, state x y [] → x < L*y → y < x → Fresh A B x y
  exchange : ∀ {x y s}, state x y s → L*y ≤ x → ∃ u v,
    state v u s ∧ H * (y*v) ≤ x*u ∧ Fresh A B (x*u) (y*v)

theorem carry (r : Rules A B H L) (k : ℕ) (s : List ℕ)
    (hs : r.state x y s) (h : x*s.prod < H^k*y) : Within A B (x*s.prod) y k := by
  induction k generalizing x y s with
  | zero =>
    obtain ⟨_,hy,hp⟩ := r.valid hs
    rw [pow_zero,one_mul] at h
    exact False.elim (h.not_ge (hy.trans (Nat.le_mul_of_pos_right x hp)))
  | succ k ih =>
    induction s generalizing x y with
    | nil =>
      by_cases hl : x < L*y
      · simp only [List.prod_nil,mul_one]
        rcases (r.valid hs).2.1.eq_or_lt with e|e
        · rw [e]
          exact ⟨0,Nat.zero_le _,.done _⟩
        exact finish k (r.terminal hs hl e)
      · obtain ⟨u,v,hr,hl',hf⟩ := r.exchange hs (le_of_not_gt hl)
        simp only [List.prod_nil,mul_one] at h ⊢
        refine Within.step (r.valid hr).1 hf ?_
        have hn : v * ([] : List ℕ).prod < H^k*u := by
          rw [List.prod_nil,mul_one]
          apply Nat.lt_of_mul_lt_mul_left (a := H*y)
          calc
            _ = H*(y*v) := by ring
            _ ≤ x*u := hl'
            _ < H^(k+1)*y*u := Nat.mul_lt_mul_of_pos_right h (r.valid hr).1
            _ = _ := by rw [pow_succ]; ring
        simpa using ih [] hr hn
    | cons p s smaller =>
      by_cases hl : x < L*y
      · rw [List.prod_cons,←mul_assoc] at h ⊢
        exact smaller (r.feed hs hl) h
      · obtain ⟨u,v,hr,hl',hf⟩ := r.exchange hs (le_of_not_gt hl)
        refine Within.step (r.valid hr).1 ?_ (ih _ hr ?_)
        · intro F c
          obtain ⟨a,ha,b,hb,le,haf,hbf,e⟩ := hf F c
          refine ⟨a,ha,b,hb,le,haf,hbf,?_⟩
          calc
            _ = (y*v*a)*(p::s).prod := by ring
            _ = _ := by rw [e]; ring
        · apply Nat.lt_of_mul_lt_mul_left (a := H*y)
          calc
            _ = H*(y*v)*(p::s).prod := by ring
            _ ≤ x*u*(p::s).prod := Nat.mul_le_mul_right _ hl'
            _ = x*(p::s).prod*u := by ring
            _ < H^(k+1)*y*u := Nat.mul_lt_mul_of_pos_right h (r.valid hr).1
            _ = _ := by rw [pow_succ]; ring

theorem consecutive (a : ℕ) (ha : a ∈ A) (ha' : 1 < a)
    (c : Chain A B a 1 k) (cap : 1+2*k ≤ B) :
    ∃ U V : Finset ℕ, U ⊆ A ∧ V ⊆ A ∧ Disjoint U V ∧
      1 ≤ U.card ∧ U.card = k ∧ V.card = U.card+1 ∧ U.prod id = V.prod id := by
  obtain ⟨U,V,u,v,d,e,f,l,t,z⟩ := realize c {a} (by simpa using cap)
  simp only [disjoint_singleton_right] at d e
  rw [one_mul] at z
  have pos : 1 ≤ U.card := by
    by_contra! hh
    have h₁ : U = ∅ := card_eq_zero.mp (by omega)
    have h₂ : V = ∅ := card_eq_zero.mp (by omega)
    simp [h₁,h₂] at z
    omega
  exact ⟨U,insert a V,u,insert_subset ha v,disjoint_insert_right.mpr ⟨d,f⟩,
    pos,t,by rw [card_insert_of_notMem e,l],by rw [prod_insert e,id_eq,z]⟩

end ProductLengths
