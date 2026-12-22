import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean

/-!
# 37(1), 37(2) · l:cost
A standalone common proof with a real leading coefficient and epsilon bounds.
The finite deletion inequality is also included in each of the two main files.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset
namespace Turan

abbrev Graph (V : Type) := Finset (Finset V)
def Uniform {V : Type} (H : Graph V) (r : ℕ) := ∀ e ∈ H, e.card = r
abbrev Property := (V : Type) → [DecidableEq V] → Graph V → Prop

def Realized (r n : ℕ) (P : Property) (m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Graph V),
    Fintype.card V = n ∧ Uniform H r ∧ P V H ∧ H.card = m

/-- Maximum, with value 0 on an empty feasible set. The range includes every simple family. -/
noncomputable def ex (r n : ℕ) (P : Property) : ℕ := by
  classical
  exact ((range (2^n + 1)).filter (Realized r n P)).sup id

theorem Realized.bound {r n m : ℕ} {P : Property} (h : Realized r n P m) : m ≤ ex r n P := by
  classical
  have hm : m ≤ 2^n := by
    obtain ⟨V, f, d, H, hv, _, _, hc⟩ := h
    rw [← hc, ← hv, ← Fintype.card_finset]
    exact card_le_univ _
  exact le_sup (f := id) (b := m) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm), h⟩)

end Turan

open Finset Turan
namespace Faces
variable {V : Type} [DecidableEq V] [Fintype V] {r d : ℕ} {H : Graph V}

def deg (H : Graph V) (P : Finset V) := (H.filter (fun E => P ⊆ E)).card
end Faces

open Finset Turan Faces
namespace DegreeCost
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {H : Graph V}
variable {r n m D q e b L : ℕ} {P : Property}
local notation "nV" => Fintype.card V

/-- Heredity on the given input, with the vertex set actually reduced. -/
def induced (H : Graph V) (A : Finset V) : Graph ↥A :=
  A.attach.powerset.filter fun E => E.map (Function.Embedding.subtype (· ∈ A)) ∈ H

omit [Fintype V] in
theorem induced_count (H : Graph V) (A : Finset V) :
    (induced H A).card = (H.filter (· ⊆ A)).card := by
  let g := Function.Embedding.subtype (· ∈ A)
  refine card_bij (fun E _ => E.map g) ?_ ?_ ?_
  · intro E he
    refine mem_filter.mpr ⟨(mem_filter.mp he).2,?_⟩
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact u.property
  · intro E _ F _ h
    exact map_injective _ h
  intro E he
  obtain ⟨he,hs⟩ := mem_filter.mp he
  have h : (E.subtype (· ∈ A)).map g = E := subtype_map_of_mem (fun _ hx => hs hx)
  exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (fun _ _ => mem_attach ..),h.symm ▸ he⟩,h⟩

theorem delete (hu : Uniform H r) (hf : ∀ A, P _ (induced H A)) (U : Finset V) :
    H.card ≤ ex r (nV-U.card) P + ∑ x ∈ U, deg H {x} := by
  let A := univ \ U
  have hv : Fintype.card ↥A = nV-U.card := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ U),card_univ]
  have hG : Uniform (induced H A) r := by
    intro E hE
    simpa using hu _ (mem_filter.mp hE).2
  have hm : (H.filter (· ⊆ A)).card ≤ ex r (nV-U.card) P := by
    rw [← induced_count]
    exact Realized.bound ⟨_,inferInstance,inferInstance,_,hv,hG,hf A,rfl⟩
  let F := fun x => H.filter fun E => ({x} : Finset V) ⊆ E
  have hs : H ⊆ H.filter (· ⊆ A) ∪ U.biUnion F := by
    intro E he
    by_cases h : E ⊆ A
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    obtain ⟨x,hx,hn⟩ := not_subset.mp h
    have hy : x ∈ U := by simpa [A] using hn
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hy,mem_filter.mpr
      ⟨he,singleton_subset_iff.mpr hx⟩⟩)
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add hm card_biUnion_le)


variable {W : Type} {F : Graph W}

def free (F : Graph W) : Property := fun V _ H =>
  ¬ ∃ e : W ↪ V, ∀ T ∈ F, T.map e ∈ H

omit [Fintype V] in
theorem heredity (h : free F V H) (A : Finset V) : free F _ (induced H A) := by
  rintro ⟨e,he⟩
  apply h
  refine ⟨e.trans (Function.Embedding.subtype (· ∈ A)),?_⟩
  intro T hT
  simpa only [map_map] using (mem_filter.mp (he _ hT)).2

variable {s : ℕ} {α ε C : ℝ}

def increments (f : ℕ → ℕ) (s : ℕ) (α : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (α-ε)*(n:ℝ)^s ≤ (f n:ℝ) - f (n-1)

theorem drift (s : ℕ) {a x : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) :
    a*(a^s-x^s) ≤ (s:ℝ)*(a-x)*a^s := by
  have hz := hx.trans ha
  induction s with
  | zero => simp
  | succ s ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have h' := mul_le_mul_of_nonneg_right ha
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr ha))
        (pow_nonneg hz s))
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith only [h,h']

/-- A single error estimate works at every index n−i with i at most m. -/
theorem uniform_steps {f : ℕ → ℕ} (h : increments f s α) (ha : 0 < α)
    (he : 0 < ε) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i ≤ m,
      (α-ε)*(n:ℝ)^s ≤ (f (n-i):ℝ) - f (n-(i+1)) := by
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  obtain ⟨M,hM'⟩ := exists_nat_gt (α*s*m/(ε/2))
  have hM := (div_lt_iff₀ (half_pos he)).mp hM'
  refine ⟨N+M+m+1,?_⟩
  intro n hn i hi
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : (n-i:ℕ) ≤ n := Nat.sub_le _ _
  have h₂ := (Nat.cast_le (α := ℝ)).mpr h₁
  have hx := Nat.cast_nonneg (α := ℝ) (n-i)
  have h₃ := drift s hx h₂
  rw [show (n:ℝ)-((n-i:ℕ):ℝ)=(i:ℝ) by rw [Nat.cast_sub (by omega : i ≤ n)]; ring] at h₃
  have h₄ : α*s*i ≤ (n:ℝ)*(ε/2) := by
    apply le_trans _ (le_trans hM.le _)
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi)
        (mul_nonneg ha.le (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (half_pos he).le
  have h₅ : α*((n:ℝ)^s-((n-i:ℕ):ℝ)^s) ≤ ε/2*(n:ℝ)^s := by
    apply le_of_mul_le_mul_left _ h₀
    linarith only [mul_le_mul_of_nonneg_left h₃ ha.le,
      mul_le_mul_of_nonneg_right h₄ (pow_nonneg h₀.le s)]
  have h₆ := hN (n-i) (by omega)
  rw [show n-i-1 = n-(i+1) by omega] at h₆
  linarith only [h₅,h₆,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx h₂ s) (half_pos he).le]

theorem accum {f : ℕ → ℕ} {x : ℝ}
    (hs : ∀ i < m, x ≤ (f (n-i):ℝ) - f (n-(i+1))) :
    m*x ≤ (f n:ℝ) - f (n-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := ih (fun i hi => hs i (by omega))
    rw [Nat.cast_succ]
    linarith only [hh,hs m (by omega)]

/-- First conclusion of l:cost, uniformly over all sets of at most m vertices.
The increment assumption only needs its lower half. -/
theorem total (h : increments (fun n => ex r n (free F)) (r-1) α)
    (ha : 0 < α) (m : ℕ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V] (H : Graph V) (L : ℝ),
      N ≤ Fintype.card V → Uniform H r → free F V H →
      (ex r (Fintype.card V) (free F):ℝ) ≤ H.card + L →
      ∀ U : Finset V, U.card ≤ m →
      ∑ x ∈ U, (α*(Fintype.card V:ℝ)^(r-1) - deg H {x}) ≤
        L + ε*(Fintype.card V:ℝ)^(r-1) := by
  let δ := ε / ((m:ℝ)+1)
  have hm : 0 < (m:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hd : 0 < δ := div_pos he hm
  obtain ⟨N,hN⟩ := uniform_steps h ha hd m
  refine ⟨N,?_⟩
  intro V _ _ H L hn hu hf hh U hs
  have h₀ := accum (n:=(Fintype.card V)) (m:=U.card) (f:=fun n => ex r n (free F))
    (x:=(α-δ)*((Fintype.card V):ℝ)^(r-1)) (fun i hi => hN (Fintype.card V) hn i (hi.le.trans hs))
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr (delete hu (heredity hf) U)
  rw [Nat.cast_add,Nat.cast_sum] at h₁
  have h₂ : (U.card:ℝ)*δ ≤ ε := by
    have h₃ := (Nat.cast_le (α:=ℝ)).mpr hs
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (U.card:ℝ) ≤ (m:ℝ)+1 by linarith only [h₃]) hd.le)
    exact le_of_eq (mul_div_cancel₀ _ hm.ne')
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  dsimp only at h₀
  linarith only [h₀,h₁,hh,mul_le_mul_of_nonneg_right h₂ (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) (r-1))]

/-- Second conclusion of l:cost, with a bound independent of the order of H. -/
theorem bounded (h : increments (fun n => ex r n (free F)) (r-1) α)
    (ha : 0 < α) (C : ℝ) (he : 0 < ε) :
    ∃ N m : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V] (H : Graph V),
      N ≤ Fintype.card V → Uniform H r → free F V H →
      (ex r (Fintype.card V) (free F):ℝ) ≤ H.card + C*(Fintype.card V:ℝ)^(r-1) →
      (univ.filter fun x => (deg H {x}:ℝ) ≤ (1-ε)*α*(Fintype.card V:ℝ)^(r-1)).card < m := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((C+1)/(ε*α))
  have hm' := (div_lt_iff₀ (mul_pos he ha)).mp hm
  obtain ⟨N,hN⟩ := total h ha m (by norm_num : (0:ℝ)<1)
  refine ⟨N+1,m,?_⟩
  intro V _ _ H hn hu hf hh
  by_contra! hb
  obtain ⟨U,hs,hc⟩ := exists_subset_card_eq hb
  let p := ((Fintype.card V):ℝ)^(r-1)
  have hp : 0 < p := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have h₀ := hN H _ (by omega) hu hf hh U hc.le
  have h₁ : (∑ _x ∈ U, ε*α*p) ≤ ∑ x ∈ U, (α*p - deg H {x}) := by
    apply sum_le_sum
    intro x hx
    have h₂ : (deg H {x}:ℝ) ≤ (1-ε)*α*p := (mem_filter.mp (hs hx)).2
    linarith only [h₂]
  rw [sum_const,nsmul_eq_mul,hc] at h₁
  have h₃ := h₁.trans h₀
  change (m:ℝ)*(ε*α*p) ≤ C*p+1*p at h₃
  linarith only [h₃,mul_lt_mul_of_pos_right hm' hp]

end DegreeCost

#check DegreeCost.total
#check DegreeCost.bounded
#print axioms Turan.Realized.bound
#print axioms DegreeCost.induced_count
#print axioms DegreeCost.delete
#print axioms DegreeCost.heredity
#print axioms DegreeCost.drift
#print axioms DegreeCost.uniform_steps
#print axioms DegreeCost.accum
#print axioms DegreeCost.total
#print axioms DegreeCost.bounded
