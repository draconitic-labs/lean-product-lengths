module

public import Lengths.Carry
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Sharp finite lengths

If A misses at most e members of [1,N], each prime p up to H has
many pairs m,pm in A as long as H(2e+4r+3) ≤ N. If the r-element
subsets of these primes outnumber the holes and H^r ≤ N, one such
product is in A. This yields an identity of lengths r and r+1.

On the other hand, if N^(r-1) ≤ e^r, deleting the first e integers
prevents all shorter identities.
-/

@[expose] public section
namespace ProductLengths
open Finset

variable {N e H r B p : ℕ} {A S : Finset ℕ}

def Identity (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ U V : Finset ℕ, U ⊆ A ∧ V ⊆ A ∧ Disjoint U V ∧
    1 ≤ U.card ∧ U.card ≤ k ∧ V.card = U.card+1 ∧ U.prod id = V.prod id

def AtLength (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ U V : Finset ℕ, U ⊆ A ∧ V ⊆ A ∧ Disjoint U V ∧
    1 ≤ U.card ∧ U.card = k ∧ V.card = U.card+1 ∧ U.prod id = V.prod id

theorem AtLength.bounded (h : AtLength A r) : Identity A r := by
  obtain ⟨U,V,u,v,d,pos,eq,hv,w⟩ := h
  exact ⟨U,V,u,v,d,pos,eq.le,hv,w⟩

/-- This estimate also works for composite multipliers. -/
theorem exchange_of_holes (missing : (Icc 1 N \ A).card ≤ e)
    (hp : 1 < p) (size : p*(2*e+2*B+1) ≤ N) : Fresh A B p 1 := by
  let T := Icc 1 (2*e+2*B+1)
  let bad (q : ℕ) := T.filter (fun i => q*i ∉ A)
  have bound (q : ℕ) (h : 1 ≤ q) (hq : q ≤ p) : (bad q).card ≤ e := by
    refine le_trans (card_le_card_of_injOn (fun i => q*i) ?_ ?_) missing
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      obtain ⟨lo,up⟩ := mem_Icc.mp hi
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h lo, (Nat.mul_le_mul hq up).trans size⟩,hb⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left h hij
  let W := bad 1 ∪ bad p
  have b : W.card ≤ e+e := (card_union_le _ _).trans
    (Nat.add_le_add (bound 1 le_rfl hp.le) (bound p hp.le le_rfl))
  apply fresh_of_many (by decide) hp (T \ W)
  · have h := le_card_sdiff W T
    have c : T.card = 2*e+2*B+1 := by simp [T,Nat.card_Icc]
    omega
  intro i hi
  obtain ⟨ht,hb⟩ := mem_sdiff.mp hi
  have h0 := (mem_Icc.mp ht).1
  have hn : i ∉ bad 1 ∧ i ∉ bad p := by simpa only [W,mem_union,not_or] using hb
  simp [bad,ht] at hn
  exact ⟨h0,hn.2,by simpa using hn.1⟩

theorem product_chain (h : ∀ p ∈ S, Fresh A B p 1) :
    Chain A B (S.prod id) 1 S.card := by
  induction S using Finset.induction with
  | empty => simpa using (Chain.done (A:=A) (B:=B) 1)
  | @insert p S hp ih =>
    rw [prod_insert hp,card_insert_of_notMem hp,id_eq]
    refine .step (u:=1) (v:=S.prod id) (by decide) ?_
      (ih fun q hq => h q (mem_insert_of_mem hq))
    intro F hf
    obtain ⟨a,ha,b,hb,l,u,v,w⟩ := h p (mem_insert_self _ _) F hf
    refine ⟨a,ha,b,hb,l,u,v,?_⟩
    rw [one_mul] at w
    rw [one_mul,mul_one,w]
    ring

theorem reserve (hr : 0 < r) (hpow : H^r ≤ N)
    (many : e < (Nat.primeCounting H).choose r) (missing : (Icc 1 N \ A).card ≤ e) :
    ∃ S ∈ powersetCard r (Nat.primesLE H), S.prod id ∈ A ∧ 1 < S.prod id := by
  let P := powersetCard r (Nat.primesLE H)
  have card : e < P.card := by
    unfold P
    rwa [card_powersetCard,Nat.primesLE_card_eq_primeCounting]
  have prod (s : Finset ℕ) (hs : s ∈ P) : 1 < s.prod id ∧ s.prod id ≤ N := by
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hs
    constructor
    · have h := prod_lt_prod_of_nonempty₀ (f:=fun _ => (1:ℕ)) (g:=id) (s:=s)
        (fun _ _ => Nat.one_pos) (fun _ h => Nat.one_lt_of_mem_primesLE (sub h))
        (card_pos.mp (eq.symm ▸ hr))
      simpa using h
    · have h := prod_le_prod₀ (s:=s) (f:=id) (g:=fun _ => H) (fun _ _ => Nat.zero_le _)
        (fun _ h => Nat.le_of_mem_primesLE (sub h))
      rw [prod_const,eq] at h
      exact h.trans hpow
  by_contra! no
  apply card.not_ge
  refine (card_le_card_of_injOn (fun s : Finset ℕ => s.prod id) ?_ ?_).trans missing
  · intro s hs
    obtain ⟨l,u⟩ := prod s hs
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨l.le,u⟩,fun h => (no s hs h).not_gt l⟩
  · have key (s : Finset ℕ) (hs : s ∈ P) : (s.prod id).primeFactors = s :=
      Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE ((mem_powersetCard.mp hs).1 hp)
    intro s hs t ht h
    exact (key s hs).symm.trans ((congrArg Nat.primeFactors h).trans (key t ht))

theorem finite_upper (hr : 0 < r) (hpow : H^r ≤ N)
    (size : H*(2*e+4*r+3) ≤ N) (many : e < (Nat.primeCounting H).choose r)
    (missing : (Icc 1 N \ A).card ≤ e) : AtLength A r := by
  obtain ⟨S,hS,ha,ha'⟩ := reserve hr hpow many missing
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hS
  apply consecutive (B:=1+2*r) _ ha ha' _ le_rfl
  rw [← eq]
  apply product_chain
  intro p hp
  apply exchange_of_holes missing (Nat.one_lt_of_mem_primesLE (sub hp))
  rw [eq]
  exact (Nat.mul_le_mul (Nat.le_of_mem_primesLE (sub hp)) (by omega)).trans size


/-- Keeping the last N-e integers rules out every smaller length. -/
theorem terminal_lower (he : 0 < e) (heN : e ≤ N)
    (size : N^r ≤ e^(r+1)) : ¬Identity (Ioc e N) r := by
  rintro ⟨U,V,hU,hV,-,lo,hu,eq,mul⟩
  have lv : V.Nonempty := card_pos.mp (by omega)
  have h := prod_lt_prod_of_nonempty₀ (f:=fun _ => e) (g:=id) (s:=V)
    (fun _ _ => he) (fun v hv => (mem_Ioc.mp (hV hv)).1) lv
  have h' := prod_le_prod₀ (f:=id) (g:=fun _ => N) (s:=U)
    (fun _ _ => Nat.zero_le _) (fun u hu => (mem_Ioc.mp (hU hu)).2)
  rw [prod_const,eq,←mul] at h
  rw [prod_const] at h'
  apply size.not_gt
  calc
    e^(r+1) = e^(U.card+1)*e^(r-U.card) := by rw [←pow_add]; congr 1; omega
    _ < N^U.card*N^(r-U.card) :=
      Nat.mul_lt_mul_of_lt_of_le (h.trans_le h') (Nat.pow_le_pow_left heN _) (pow_pos (he.trans_le heN) _)
    _ = N^r := by rw [←pow_add,Nat.add_sub_of_le hu]

/-- Every set in the given class has a solution at budget r+1, and
some member of the class fails at budget r. -/
theorem sharp (he : 0 < e) (heN : e ≤ N)
    (hpow : H^(r+1) ≤ N) (size : H*(2*e+4*(r+1)+3) ≤ N)
    (many : e < (Nat.primeCounting H).choose (r+1)) (low : N^r ≤ e^(r+1)) :
    (∀ A ⊆ Icc 1 N, (Icc 1 N \ A).card ≤ e → AtLength A (r+1)) ∧
    ∃ A ⊆ Icc 1 N, (Icc 1 N \ A).card ≤ e ∧ ¬Identity A r := by
  refine ⟨fun _ _ m => finite_upper (Nat.succ_pos _) hpow size many m, Ioc e N,
    ?_, ?_, terminal_lower he heN low⟩
  · intro x hx
    have := mem_Ioc.mp hx
    exact mem_Icc.mpr (by omega)
  · have hs : Icc 1 N \ Ioc e N ⊆ Icc 1 e := by
      intro x hx
      simp only [mem_sdiff,mem_Icc,mem_Ioc] at hx ⊢
      omega
    simpa [Nat.card_Icc] using card_le_card hs

end ProductLengths
