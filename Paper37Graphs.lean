import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain

section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k : ℕ}

def edgesTuran (n k : ℕ) := (turanGraph n k).edgeFinset.card

theorem turan_unique (hk : 0 < k) (hf : G.CliqueFree (k+1)) :
    G.edgeFinset.card ≤ edgesTuran (Fintype.card V) k ∧
      (G.edgeFinset.card=edgesTuran (Fintype.card V) k ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) k)) := by
  refine ⟨by simpa only [edgesTuran,card_edgeFinset_turanGraph] using hf.card_edgeFinset_le,?_⟩
  constructor
  · intro h
    apply (isTuranMaximal_iff_nonempty_iso_turanGraph hk).mp
    constructor
    · exact hf
    intro H _ hH
    rw [h]
    simpa only [edgesTuran,card_edgeFinset_turanGraph] using hH.card_edgeFinset_le
  rintro ⟨f⟩
  exact f.card_edgeFinset_eq

theorem turan_increment (hk : 0 < k) :
    edgesTuran (n+1) k=edgesTuran n k+(n-n/k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<k
    · unfold edgesTuran
      have hf : turanGraph (n+1) k = ⊤ := (turanGraph_eq_top).mpr (Or.inr (by omega))
      have hg : turanGraph n k = ⊤ := (turanGraph_eq_top).mpr (Or.inr hn.le)
      have hh' : turanGraph (n+1) k ≃g (⊤ : SimpleGraph (Fin (n+1))) :=
        ⟨Equiv.refl _,by intro a b; simp [hf]⟩
      have hi' : turanGraph n k ≃g (⊤ : SimpleGraph (Fin n)) :=
        ⟨Equiv.refl _,by intro a b; simp [hg]⟩
      have hh := hh'.card_edgeFinset_eq
      have hi := hi'.card_edgeFinset_eq
      rw [Nat.div_eq_of_lt hn,Nat.sub_zero,hh,hi,card_edgeFinset_top_eq_card_choose_two,
        card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,Fintype.card_fin,
        Nat.choose_succ_succ,Nat.choose_one_right]
      change n+n.choose 2=n.choose 2+n
      omega
    let m := n-k
    have hm : m<n := by unfold m; omega
    have hmn : n=m+k := by unfold m; omega
    have hh := ih m hm
    have ha : edgesTuran (n+1) k=edgesTuran (m+1) k+(m+1)*(k-1)+k.choose 2 := by
      rw [show n+1=(m+1)+k by omega,edgesTuran,card_edgeFinset_turanGraph_add,edgesTuran]
    have hb : edgesTuran n k=edgesTuran m k+m*(k-1)+k.choose 2 := by
      rw [hmn,edgesTuran,card_edgeFinset_turanGraph_add,edgesTuran]
    have hq : n/k=m/k+1 := by rw [hmn,Nat.add_div_right _ hk]
    have ha₀ : m/k ≤ m := Nat.div_le_self _ _
    have hb₀ : n/k ≤ n := Nat.div_le_self _ _
    have hu : (m+1)*(k-1)=m*(k-1)+(k-1) := by ring
    omega

theorem min_degree_bound (hk : 2 ≤ k) (hn : 0 < Fintype.card V)
    (hf : G.CliqueFree (k+1)) (h : ¬ G.Colorable k) :
    G.minDegree ≤ (Fintype.card V-1)-(Fintype.card V)/k := by
  let n := Fintype.card V
  let q := n/k
  have hk' : 0 < k := by omega
  have hn' : 0 < n := hn
  have hp : 0 < 3*k-1 := by omega
  have he : G.minDegree ≤ (3*k-4)*n/(3*k-1) := by
    by_contra! he
    exact h (colorable_of_cliqueFree_lt_minDegree hf he)
  have hq : k*q ≤ n := Nat.mul_div_le _ _
  have hq' : q < n := by
    have h := Nat.mul_le_mul_right q hk
    omega
  have ht : (3*k-4)*n/(3*k-1) < n-q := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have he₁ := congrArg (n*·) (Nat.sub_add_cancel (by omega : 4 ≤ 3*k))
    have he₂ := congrArg ((n-q)*·) (Nat.sub_add_cancel (by omega : 1 ≤ 3*k))
    have he₃ := congrArg (fun x => x*(3*k-1)) (Nat.sub_add_cancel hq'.le)
    dsimp only at he₁ he₂ he₃
    have hqt : (3*k-1)*q < 3*n := by
      by_cases hq₀ : q=0
      · rw [hq₀,mul_zero]
        omega
      have he₄ : (3*k-1)*q+q=(3*k)*q := by
        nth_rw 2 [← one_mul q]
        rw [← add_mul,Nat.sub_add_cancel (by omega : 1≤3*k)]
      linarith only [he₄,hq,Nat.pos_of_ne_zero hq₀]
    have he₀ := congrArg (n*·) (Nat.sub_add_cancel (by omega : 1 ≤ 3*k))
    linarith only [he₀,he₁,he₃,hqt]
  have ht' : G.minDegree ≤ (n-1)-q := by omega
  exact ht'


theorem turan_colorable (hk : 0<k) : (turanGraph n k).Colorable k :=
  ⟨Coloring.mk (fun v => ⟨v.val%k,Nat.mod_lt _ hk⟩)
    (fun h he => (turanGraph_adj.mp h) (congrArg Fin.val he))⟩

theorem loss_two_k (hk : 2 ≤ k) (hn : Fintype.card V=2*k)
    (hf : G.CliqueFree (k+1)) (hc : ¬G.Colorable k) :
    G.edgeFinset.card+(Fintype.card V)/k ≤ edgesTuran (Fintype.card V) k+1 := by
  obtain ⟨h₁,h₂⟩ := turan_unique (show 0<k by omega) hf
  have hlt : G.edgeFinset.card < edgesTuran (Fintype.card V) k := by
    by_contra! hl
    obtain ⟨f⟩ := h₂.mp (le_antisymm h₁ hl)
    exact hc (Colorable.of_hom f.toHom (turan_colorable (by omega)))
  have hz : Fintype.card V/k=2 := by rw [hn,Nat.mul_div_cancel _ (by omega : 0<k)]
  omega

theorem induction_reduction {k : ℕ} (hk : 2 ≤ k)
    (base : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2*k+1 ≤ Fintype.card V → G.CliqueFree (k+1) → ¬G.Colorable k →
      (∃ x : V, (G.induce ({x}ᶜ : Set V)).Colorable k) →
      G.edgeFinset.card+(Fintype.card V)/k ≤ edgesTuran (Fintype.card V) k+1) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2*k ≤ Fintype.card V → G.CliqueFree (k+1) → ¬G.Colorable k →
      G.edgeFinset.card+(Fintype.card V)/k ≤ edgesTuran (Fintype.card V) k+1 := by
  have main (n : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=n → 2*k ≤ n → G.CliqueFree (k+1) → ¬G.Colorable k →
      G.edgeFinset.card+(Fintype.card V)/k ≤ edgesTuran (Fintype.card V) k+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ hn hl hf hc
      by_cases he : n=2*k
      · exact loss_two_k hk (hn.trans he) hf hc
      by_cases hp : ∃ x : V, (G.induce ({x}ᶜ : Set V)).Colorable k
      · exact base V G (by omega) hf hc hp
      haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x,hx⟩ := G.exists_minimal_degree_vertex
      let U : Set V := {x}ᶜ
      let T := G.induce U
      have hU : Fintype.card ↥U=n-1 := by
        change Fintype.card {u : V // u ≠ x}=n-1
        rw [Fintype.card_subtype_compl,hn,Fintype.card_subtype_eq]
      have hT : T.CliqueFree (k+1) := CliqueFree.comap (show T ↪g G from ⟨Function.Embedding.subtype _,by intros; rfl⟩) hf
      have hnc : ¬T.Colorable k := fun h => hp ⟨x,h⟩
      have hbound := ih (n-1) (by omega) ↥U T hU (by omega) hT hnc
      have hdelta := min_degree_bound hk (G:=G) (by omega) hf hc
      have hsum : T.edgeFinset.card+G.degree x=G.edgeFinset.card := by
        rw [show T.edgeFinset.card=(G.induce ({x}ᶜ : Set V)).edgeFinset.card from rfl,
          G.card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
        have hs : G.degree x ≤ G.edgeFinset.card := by
          rw [← card_incidenceFinset_eq_degree]
          exact card_le_card (G.incidenceFinset_subset x)
        omega
      have hi := turan_increment (n:=n-1) (show 0<k by omega)
      rw [show n-1+1=n by omega] at hi
      rw [hU] at hbound
      rw [hn] at hdelta ⊢
      have hx' : G.degree x=G.minDegree := hx.symm
      have hq : n/k ≤ n-1 := by
        have h₁ := Nat.mul_div_le n k
        have h₂ := Nat.mul_le_mul_right (n/k) hk
        omega
      have hq' : (n-1)/k ≤ n-1 := Nat.div_le_self _ _
      omega
  intro V _ _ G _ hn hf hd
  exact main (Fintype.card V) V G rfl hn hf hd

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k : ℕ} {v : V}
local notation "Old" => {x : V // x ≠ v}

def slots (c : Old → Fin k) (i : Fin k) : Finset Old :=
  univ.filter (fun x => c x=i)

theorem in_slots {c : Old → Fin k} {i : Fin k} {x : Old} : x ∈ slots c i ↔ c x=i := by
  simp [slots]

def Singles (c : Old → Fin k) : Finset V :=
  insert v ((univ.filter (fun x : Old => (slots c (c x)).card=1)).map (Function.Embedding.subtype _))

theorem in_singles {c : Old → Fin k} {x : Old} :
    x.val ∈ Singles c ↔ (slots c (c x)).card=1 := by
  simp only [Singles,mem_insert,mem_map,mem_filter,mem_univ,true_and,
    Function.Embedding.subtype_apply,x.property,false_or]
  exact ⟨fun ⟨u,hu,he⟩ => (Subtype.ext he : u=x) ▸ hu,fun h => ⟨x,h,rfl⟩⟩

def Eligible (G : SimpleGraph V) [DecidableRel G.Adj] (c : Old → Fin k) (i : Fin k) : Finset Old :=
  (slots c i).filter fun x => ∀ y ∈ Singles c, G.Adj x.val y

theorem slots_nonempty (hc : ¬G.Colorable k) (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin k))
    (i : Fin k) : (slots c i).Nonempty := by
  by_contra! h
  let f (x : V) := if h : x=v then i else c ⟨x,h⟩
  have hf (x : Old) : f x=c x := dif_neg x.property
  have hv : f v=i := by simp [f]
  apply hc
  refine ⟨Coloring.mk f ?_⟩
  intro x y he heq
  by_cases hx : x=v
  · subst x
    have hy : y ≠ v := he.ne.symm
    rw [hv,hf ⟨y,hy⟩] at heq
    have hh : (⟨y,hy⟩ : Old) ∈ slots c i := in_slots.mpr heq.symm
    rw [h] at hh
    exact notMem_empty _ hh
  by_cases hy : y=v
  · subst y
    rw [hf ⟨x,hx⟩,hv] at heq
    have hh : (⟨x,hx⟩ : Old) ∈ slots c i := in_slots.mpr heq
    rw [h] at hh
    exact notMem_empty _ hh
  exact c.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from he)
    ((hf ⟨x,hx⟩).symm.trans (heq.trans (hf ⟨y,hy⟩)))

theorem singleton_unique {c : Old → Fin k} {x y : Old} (hx : (slots c (c x)).card=1)
    (hy : c y=c x) : y=x :=
  card_le_one.mp hx.le y (in_slots.mpr hy) x (in_slots.mpr rfl)

theorem singles_clique (hc : ¬G.Colorable k) (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin k)) :
    G.IsClique (Singles c : Set V) := by
  intro x hx y hy hxy
  by_contra h
  by_cases hxv : x=v
  · subst x
    let y' : Old := ⟨y,hxy.symm⟩
    have hy₀ := in_singles.mp (show y'.val ∈ Singles c from hy)
    let f (x : V) := if h : x=v then c y' else c ⟨x,h⟩
    apply hc
    refine ⟨Coloring.mk f ?_⟩
    intro a b hab heq
    by_cases ha : a=v
    · subst a
      have hb := hab.ne.symm
      have hb₀ : c y' = c (⟨b,hb⟩ : Old) := by simpa only [f,dif_pos rfl,dif_neg hb] using heq
      have h₀ := congrArg Subtype.val (singleton_unique hy₀ hb₀.symm)
      change b=y at h₀
      exact h (by simpa only [h₀] using hab)
    by_cases hb : b=v
    · subst b
      have h₁ : c (⟨a,ha⟩ : Old) = c y' := by simpa only [f,dif_pos rfl,dif_neg ha] using heq
      have h₀ := congrArg Subtype.val (singleton_unique hy₀ h₁)
      change a=y at h₀
      exact h (by simpa only [h₀] using hab.symm)
    exact c.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab)
      (by simpa only [f,dif_neg ha,dif_neg hb] using heq)
  by_cases hyv : y=v
  · subst y
    let x' : Old := ⟨x,hxv⟩
    have hx₀ := in_singles.mp (show x'.val ∈ Singles c from hx)
    let f (x : V) := if h : x=v then c x' else c ⟨x,h⟩
    apply hc
    refine ⟨Coloring.mk f ?_⟩
    intro a b hab heq
    by_cases ha : a=v
    · subst a
      have hb := hab.ne.symm
      have hb₀ : c x' = c (⟨b,hb⟩ : Old) := by simpa only [f,dif_pos rfl,dif_neg hb] using heq
      have h₀ := congrArg Subtype.val (singleton_unique hx₀ hb₀.symm)
      change b=x at h₀
      exact h (by simpa only [h₀] using hab.symm)
    by_cases hb : b=v
    · subst b
      have h₁ : c (⟨a,ha⟩ : Old) = c x' := by simpa only [f,dif_pos rfl,dif_neg ha] using heq
      have h₀ := congrArg Subtype.val (singleton_unique hx₀ h₁)
      change a=x at h₀
      exact h (by simpa only [h₀] using hab)
    exact c.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab)
      (by simpa only [f,dif_neg ha,dif_neg hb] using heq)
  let x' : Old := ⟨x,hxv⟩
  let y' : Old := ⟨y,hyv⟩
  have hx₀ := in_singles.mp (show x'.val ∈ Singles c from hx)
  have hy₀ := in_singles.mp (show y'.val ∈ Singles c from hy)
  have hcols : c x' ≠ c y' := fun he => hxy (congrArg Subtype.val (singleton_unique hy₀ he))
  let f (z : V) := if z=y then c x' else if h : z=v then c y' else c ⟨z,h⟩
  have hY : f y=c x' := if_pos rfl
  have hV : f v=c y' := by simp [f,Ne.symm hyv]
  have hOther (a : V) (ha : a≠y) (hb : a≠v) : f a=c ⟨a,hb⟩ := by simp [f,ha,hb]
  have hAtY (a : V) (ha : a ≠ y) (heq : f a=f y) : ¬G.Adj a y := by
    by_cases hav : a=v
    · subst a
      rw [hV,hY] at heq
      exact (hcols heq.symm).elim
    rw [hOther a ha hav,hY] at heq
    have he := congrArg Subtype.val (singleton_unique hx₀ heq)
    change a=x at he
    exact fun hadj => h (by simpa only [he] using hadj)
  have hAtV (a : V) (ha : a≠v) (heq : f a=f v) : False := by
    by_cases hay : a=y
    · subst a
      rw [hY,hV] at heq
      exact hcols heq
    rw [hOther a hay ha,hV] at heq
    exact hay (congrArg Subtype.val (singleton_unique hy₀ heq))
  apply hc
  refine ⟨Coloring.mk f ?_⟩
  intro a b hab heq
  by_cases ha : a=y
  · subst a
    exact hAtY b hab.ne.symm heq.symm hab.symm
  by_cases hb : b=y
  · subst b
    exact hAtY a hab.ne heq hab
  by_cases hav : a=v
  · subst a
    exact hAtV b hab.ne.symm heq.symm
  by_cases hbv : b=v
  · subst b
    exact hAtV a hab.ne heq
  rw [hOther _ ha hav,hOther _ hb hbv] at heq
  exact c.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a,hav⟩ ⟨b,hbv⟩ from hab) heq

theorem eligible_nonempty (hc : ¬G.Colorable k) (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin k))
    (i : Fin k) (hi : 2 ≤ (slots c i).card) : (Eligible G c i).Nonempty := by
  classical
  by_contra! h
  have hPick (x : Old) (hx : c x=i) : ∃ y ∈ Singles c, ¬G.Adj x.val y := by
    by_contra! hn
    have he : x ∈ Eligible G c i := mem_filter.mpr ⟨in_slots.mpr hx,hn⟩
    rw [h] at he
    exact notMem_empty _ he
  let colorY (y : V) := if h : y=v then i else c ⟨y,h⟩
  let f (x : V) := if h : x=v then i else if hi : c ⟨x,h⟩=i then
    colorY (Classical.choose (hPick ⟨x,h⟩ hi)) else c ⟨x,h⟩
  have hv : f v=i := by simp [f]
  have hF (x : Old) (hx : c x ≠ i) : f x=c x := by simp [f,x.property,hx]
  have hY (x : Old) (hx : c x=i) :
      ∃ y ∈ Singles c, ¬ G.Adj x.val y ∧ f x=colorY y := by
    have h₀ := Classical.choose_spec (hPick x hx)
    exact ⟨_,h₀.1,h₀.2,by simp [f,x.property,hx]⟩
  have hSingle (x : Old) (y : V) (hy : y ∈ Singles c)
      (hny : ¬G.Adj x.val y) (z : V) (hz : z=v ∨ ∃ z' : Old, z'.val=z ∧ c z' ≠ i)
      (hcol : f z=colorY y) : ¬G.Adj x.val z := by
    suffices he : z=y from he.symm ▸ hny
    rcases hz with hz|⟨z',hz,he⟩
    · subst z
      by_cases hyv : y=v
      · exact hyv.symm
      have hv' : c (⟨y,hyv⟩ : Old)=i := by simpa only [hv,colorY,dif_neg hyv] using hcol.symm
      have hs : (slots c (c (⟨y,hyv⟩ : Old))).card=1 := in_singles.mp hy
      rw [hv'] at hs
      omega
    subst z
    by_cases hyv : y=v
    · subst y
      exact (he (by simpa only [hF z' he,colorY,dif_pos rfl] using hcol)).elim
    have hm : (slots c (c (⟨y,hyv⟩ : Old))).card=1 := in_singles.mp hy
    have hx' : c z'=c (⟨y,hyv⟩ : Old) := by simpa only [hF z' he,colorY,dif_neg hyv] using hcol
    exact congrArg Subtype.val (singleton_unique hm hx')
  apply hc
  refine ⟨Coloring.mk f ?_⟩
  intro x y he heq
  by_cases hx : x=v
  · subst x
    let y' : Old := ⟨y,he.ne.symm⟩
    by_cases hy : c y'=i
    · obtain ⟨a,ha,han,hae⟩ := hY y' hy
      exact hSingle y' a ha han v (Or.inl rfl) (heq.trans hae) he.symm
    exact hy ((hF y' hy).symm.trans (heq.symm.trans hv))
  by_cases hy : y=v
  · subst y
    let x' : Old := ⟨x,hx⟩
    by_cases ha : c x'=i
    · obtain ⟨a,ha,han,hae⟩ := hY x' ha
      exact hSingle x' a ha han v (Or.inl rfl) (heq.symm.trans hae) he
    exact ha ((hF x' ha).symm.trans (heq.trans hv))
  let x' : Old := ⟨x,hx⟩
  let y' : Old := ⟨y,hy⟩
  have he' : (G.induce ({v}ᶜ : Set V)).Adj x' y' := he
  by_cases hx' : c x'=i
  · by_cases hy' : c y'=i
    · exact c.valid he' (hx'.trans hy'.symm)
    obtain ⟨a,ha,han,hae⟩ := hY x' hx'
    exact hSingle x' a ha han y (Or.inr ⟨y',rfl,hy'⟩) (heq.symm.trans hae) he
  by_cases hy' : c y'=i
  · obtain ⟨a,ha,han,hae⟩ := hY y' hy'
    exact hSingle y' a ha han x (Or.inr ⟨x',rfl,hx'⟩) (heq.trans hae) he.symm
  exact c.valid he' ((hF x' hx').symm.trans (heq.trans (hF y' hy')))

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k : ℕ} {v : V}
local notation "Old" => {x : V // x ≠ v}
variable (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin k))

abbrev Large := {i : Fin k // 2 ≤ (slots c i).card}
abbrev Tuples := (i : Large c) → ↥(Eligible G c i)
abbrev Ticket := (i : Large c) × ↥(Eligible G c i)

noncomputable def representatives (hc : ¬G.Colorable k) (f : Tuples c) (i : Fin k) : ↥(slots c i) :=
  if hi : 2 ≤ (slots c i).card then
    ⟨(f ⟨i,hi⟩).val,(mem_filter.mp (f ⟨i,hi⟩).property).1⟩
  else Classical.choice (slots_nonempty hc c i).to_subtype

theorem representatives_large (hc : ¬G.Colorable k) (f : Tuples c) (i : Large c) :
    (representatives c hc f i).val=(f i).val := by
  rw [representatives,dif_pos i.property]

theorem representatives_small (hc : ¬G.Colorable k) (f : Tuples c) (i : Fin k)
    (hi : ¬ 2 ≤ (slots c i).card) :
    (representatives c hc f i).val.val ∈ Singles c := by
  apply in_singles.mpr
  have he := in_slots.mp (representatives c hc f i).property
  rw [he]
  have := card_pos.mpr (slots_nonempty hc c i)
  omega

theorem tuple_has_gap (hc : ¬G.Colorable k) (hf : G.CliqueFree (k+1)) (f : Tuples c) :
    ∃ i j : Large c, i.val<j.val ∧ ¬ G.Adj (f i).val.val (f j).val.val := by
  classical
  by_contra! h
  let u (i : Fin k) : V := (representatives c hc f i).val.val
  have hNo (i : Fin k) : u i ≠ v := (representatives c hc f i).val.property
  have hInj : Function.Injective u := by
    intro i j he
    have hi := in_slots.mp (representatives c hc f i).property
    have hj := in_slots.mp (representatives c hc f j).property
    have he' : (representatives c hc f i).val=(representatives c hc f j).val := Subtype.ext he
    rw [he',hj] at hi
    exact hi.symm
  have hS := singles_clique hc c
  have hAdj (i j : Fin k) (hne : i ≠ j) : G.Adj (u i) (u j) := by
    by_cases hi : 2 ≤ (slots c i).card
    · have hui : (representatives c hc f i).val=(f ⟨i,hi⟩).val :=
        representatives_large c hc f ⟨i,hi⟩
      by_cases hj : 2 ≤ (slots c j).card
      · have huj : (representatives c hc f j).val=(f ⟨j,hj⟩).val :=
          representatives_large c hc f ⟨j,hj⟩
        change G.Adj (representatives c hc f i).val.val (representatives c hc f j).val.val
        rw [hui,huj]
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · exact h ⟨i,hi⟩ ⟨j,hj⟩ hlt
        exact (h ⟨j,hj⟩ ⟨i,hi⟩ hgt).symm
      have hp := (mem_filter.mp (f ⟨i,hi⟩).property).2 _ (representatives_small c hc f j hj)
      change G.Adj (representatives c hc f i).val.val (u j)
      rwa [hui]
    by_cases hj : 2 ≤ (slots c j).card
    · have huj : (representatives c hc f j).val=(f ⟨j,hj⟩).val :=
        representatives_large c hc f ⟨j,hj⟩
      have hp := (mem_filter.mp (f ⟨j,hj⟩).property).2 _ (representatives_small c hc f i hi)
      change G.Adj (u i) (representatives c hc f j).val.val
      rw [huj]
      exact hp.symm
    exact hS (representatives_small c hc f i hi) (representatives_small c hc f j hj) (hInj.ne hne)
  have hV (i : Fin k) : G.Adj (u i) v := by
    have hv : v ∈ Singles c := mem_insert_self _ _
    by_cases hi : 2 ≤ (slots c i).card
    · have hui : (representatives c hc f i).val=(f ⟨i,hi⟩).val :=
        representatives_large c hc f ⟨i,hi⟩
      change G.Adj (representatives c hc f i).val.val v
      rw [hui]
      exact (mem_filter.mp (f ⟨i,hi⟩).property).2 _ hv
    exact hS (representatives_small c hc f i hi) hv (hNo i)
  let S := (univ : Finset (Fin k)).image u
  have hC : (insert v S).card=k+1 := by
    rw [card_insert_of_notMem (fun hv => by obtain ⟨i,_,he⟩ := mem_image.mp hv; exact hNo i he),
      card_image_of_injective _ hInj,card_univ,Fintype.card_fin]
  apply hf (insert v S)
  refine ⟨?_,hC⟩
  intro x hx y hy hne
  change x ∈ insert v S at hx
  change y ∈ insert v S at hy
  rcases mem_insert.mp hx with rfl|hx
  · rcases mem_insert.mp hy with rfl|hy
    · exact (hne rfl).elim
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (hV j).symm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rcases mem_insert.mp hy with rfl|hy
  · exact hV i
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact hAdj i j (fun he => hne (congrArg u he))

def badTickets : Finset (Ticket c × Ticket c) :=
  univ.filter (fun p => p.1.1.val<p.2.1.val ∧ ¬ G.Adj p.1.2.val.val p.2.2.val.val)

theorem ticket_minimum (hc : ¬G.Colorable k) (hf : G.CliqueFree (k+1)) :
    ∃ a b : Large c, a.val<b.val ∧
      ∀ i j : Large c, i.val<j.val →
        (Eligible G c a).card*(Eligible G c b).card ≤ (Eligible G c i).card*(Eligible G c j).card := by
  classical
  let f : Tuples c := fun i => Classical.choice (eligible_nonempty hc c i i.property).to_subtype
  obtain ⟨a,b,hab,_⟩ := tuple_has_gap c hc hf f
  let T : Finset (Large c × Large c) := univ.filter (fun p => p.1.val<p.2.val)
  obtain ⟨⟨a',b'⟩,hm,hm'⟩ := exists_min_image T (fun p =>
    (Eligible G c p.1).card*(Eligible G c p.2).card) ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩⟩
  exact ⟨a',b',(mem_filter.mp hm).2,fun i j hj => hm' (i,j) (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem fixed_coordinates {I : Type} [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] (S : Finset I) (h : (i : I) → Z i) :
    ((univ : Finset ((i : I) → Z i)).filter (fun (f : (i : I) → Z i) => ∀ i ∈ S, f i=h i)).card *
      (∏ i ∈ S,Fintype.card (Z i)) = Fintype.card ((i : I) → Z i) := by
  classical
  let A (i : I) : Finset (Z i) := if i ∈ S then {h i} else univ
  have hA : (univ : Finset ((i : I) → Z i)).filter (fun (f : (i : I) → Z i) => ∀ i ∈ S, f i=h i)=Fintype.piFinset A := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun hn i => by by_cases hi : i ∈ S <;> simp [A,hi,hn],
      fun hn i hi => by simpa [A,hi] using hn i⟩
  rw [hA,Fintype.card_piFinset,Fintype.card_pi]
  have he : ∏ i, (A i).card = ∏ i ∈ univ \ S,Fintype.card (Z i) := by
    rw [show (univ \ S)=univ.filter (· ∉ S) by ext i; simp,prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [A,hi]
  rw [he,prod_sdiff (subset_univ S)]

theorem ticket_cost (hc : ¬G.Colorable k) (hf : G.CliqueFree (k+1)) (a b : Large c)
    (hMin : ∀ i j : Large c, i.val<j.val →
        (Eligible G c a).card*(Eligible G c b).card ≤ (Eligible G c i).card*(Eligible G c j).card) :
    (Eligible G c a).card*(Eligible G c b).card ≤ (badTickets c).card := by
  classical
  let K := (Eligible G c a).card*(Eligible G c b).card
  let N := Fintype.card (Tuples c)
  let base : Tuples c := fun i => Classical.choice (eligible_nonempty hc c i i.property).to_subtype
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨base⟩
  let F (p : Ticket c × Ticket c) : Finset (Tuples c) :=
    univ.filter fun f => f p.1.1 = p.1.2 ∧ f p.2.1=p.2.2
  have hF (p) (hp : p ∈ badTickets c) : K*(F p).card ≤ N := by
    obtain ⟨⟨i,x⟩,⟨j,y⟩⟩ := p
    have hij := (mem_filter.mp hp).2.1
    have hij' : i ≠ j := fun h => (lt_irrefl i.val) (by simpa only [h] using hij)
    let f : Tuples c := Function.update (Function.update base i x) j y
    have hi : f i=x := by rw [show f i=(Function.update base i x) i from Function.update_of_ne hij' _ _,
      Function.update_self]
    have hj : f j=y := Function.update_self _ _ _
    have h := fixed_coordinates ({i,j} : Finset (Large c)) f
    have hEq : (univ.filter (fun g : Tuples c => ∀ l ∈ ({i,j} : Finset (Large c)),g l=f l)) = F (⟨i,x⟩,⟨j,y⟩) := by
      ext g
      simp [F,hi,hj]
    rw [hEq,prod_pair hij',Fintype.card_coe,Fintype.card_coe] at h
    have hh := Nat.mul_le_mul_right ((F (⟨i,x⟩,⟨j,y⟩)).card) (hMin i j hij)
    rwa [mul_comm ((Eligible G c i).card*(Eligible G c j).card),h] at hh
  have hCover : (univ : Finset (Tuples c)) ⊆ (badTickets c).biUnion F := by
    intro f _
    obtain ⟨i,j,hij,hn⟩ := tuple_has_gap c hc hf f
    exact mem_biUnion.mpr ⟨(⟨i,f i⟩,⟨j,f j⟩),mem_filter.mpr ⟨mem_univ _,hij,hn⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  have hCount := (card_le_card hCover).trans (card_biUnion_le : _ ≤ ∑ p ∈ badTickets c,(F p).card)
  rw [card_univ] at hCount
  have hSum := sum_le_sum hF
  rw [← mul_sum,sum_const,smul_eq_mul] at hSum
  apply Nat.le_of_mul_le_mul_right _ hN
  exact (Nat.mul_le_mul_left K hCount).trans hSum

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k : ℕ} {v : V}
local notation "Old" => {x : V // x ≠ v}
variable (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin k))

def completeColors (c : V → Fin k) : SimpleGraph V := (⊤ : SimpleGraph (Fin k)).comap c
instance (c : V → Fin k) : DecidableRel (completeColors c).Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

theorem completeColors_adj (c : V → Fin k) {x y : V} : (completeColors c).Adj x y ↔ c x ≠ c y :=
  top_adj _ _

theorem completeColors_free (c : V → Fin k) : (completeColors c).CliqueFree (k+1) := by
  intro S h
  have he : Set.InjOn c (S : Set V) := by
    intro x hx y hy he
    by_contra hn
    exact ((completeColors_adj c).mp (h.1 hx hy hn)) he
  have h₀ := card_le_univ (S.image c)
  rw [card_image_of_injOn he,h.2,Fintype.card_fin] at h₀
  omega

def extendColor (c : Old → Fin k) (i : Fin k) (x : V) : Fin k :=
  if h : x=v then i else c ⟨x,h⟩

def filledAround (c : Old → Fin k) : SimpleGraph V where
  Adj x y := if hx : x=v then y ≠ v else if hy : y=v then True else c ⟨x,hx⟩ ≠ c ⟨y,hy⟩
  symm := by
    intro x y hxy
    by_cases hx : x=v <;> by_cases hy : y=v <;> simp_all
    exact Ne.symm hxy
  loopless := by intro x; by_cases hx : x=v <;> simp [hx]
instance (c : Old → Fin k) : DecidableRel (filledAround c).Adj := fun x y => by
  change Decidable (if hx : x=v then y≠v else if hy : y=v then True else c ⟨x,hx⟩≠c ⟨y,hy⟩)
  split
  · infer_instance
  split <;> infer_instance

theorem filledAround_mono : G ≤ filledAround c := by
  intro x y he
  by_cases hx : x=v
  · subst x
    simpa [filledAround] using he.ne.symm
  by_cases hy : y=v
  · simp [filledAround,hx,hy]
  have hn := c.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from he)
  simpa [filledAround,hx,hy] using hn

theorem filledAround_degree (c : Old → Fin k) : (filledAround c).degree v=Fintype.card V-1 := by
  have he : (filledAround c).neighborFinset v=univ.erase v := by
    ext x
    simp [mem_neighborFinset,filledAround]
  rw [degree,he,card_erase_of_mem (mem_univ _),card_univ]

def allSlots (c : V → Fin k) (i : Fin k) := univ.filter (fun x => c x=i)

theorem completeColors_degree (c : V → Fin k) (x : V) :
    (completeColors c).degree x=Fintype.card V-(allSlots c (c x)).card := by
  have he : (completeColors c).neighborFinset x=univ \ allSlots c (c x) := by
    ext y
    rw [mem_neighborFinset,completeColors_adj,mem_sdiff]
    simp [allSlots,eq_comm]
  rw [degree,he,card_sdiff_of_subset (subset_univ _),card_univ]

theorem extendColor_card (c : Old → Fin k) (i : Fin k) :
    (allSlots (extendColor c i) i).card=(slots c i).card+1 := by
  have h : allSlots (extendColor c i) i=insert v ((slots c i).map (Function.Embedding.subtype _)) := by
    ext x
    by_cases hx : x=v
    · subst x
      simp [allSlots,extendColor]
    simp only [allSlots,mem_filter,mem_univ,true_and,mem_insert,hx,false_or,mem_map,
      Function.Embedding.subtype_apply,in_slots]
    rw [extendColor,dif_neg hx]
    exact ⟨fun h => ⟨⟨x,hx⟩,h,rfl⟩,fun ⟨y,hy,he⟩ => (Subtype.ext he : y=⟨x,hx⟩) ▸ hy⟩
  rw [h,card_insert_of_notMem,card_map]
  intro h
  obtain ⟨x,_,he⟩ := mem_map.mp h
  exact x.property he

theorem split_at (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card+G.degree v=G.edgeFinset.card := by
  rw [G.card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
  have hs : G.degree v ≤ G.edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card (G.incidenceFinset_subset v)
  omega

theorem edgeCard_congr {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj]
    (h : A=B) : A.edgeFinset.card=B.edgeFinset.card := by
  subst B
  congr 1
  ext e
  simp only [mem_edgeFinset]

theorem edgeCard_natCard (A : SimpleGraph V) [Fintype A.edgeSet] : A.edgeFinset.card=Nat.card A.edgeSet := by
  rw [Nat.card_eq_fintype_card]
  exact Set.toFinset_card _

theorem complete_margin (c : Old → Fin k) (a : Fin k) :
    (filledAround c).edgeFinset.card =
      (completeColors (extendColor c a)).edgeFinset.card+(slots c a).card := by
  have h₁ := split_at (filledAround c) v
  have h₂ := split_at (completeColors (extendColor c a)) v
  have he : (filledAround c).induce ({v}ᶜ : Set V) =
      (completeColors (extendColor c a)).induce ({v}ᶜ : Set V) := by
    ext x y
    have hx : (x : V) ≠ v := x.property
    have hy : (y : V) ≠ v := y.property
    change (filledAround c).Adj x y ↔ (completeColors (extendColor c a)).Adj x y
    rw [completeColors_adj]
    simp [filledAround,extendColor,hx,hy]
  rw [filledAround_degree] at h₁
  rw [completeColors_degree,show extendColor c a v=a by simp [extendColor],extendColor_card] at h₂
  have hc : (allSlots (extendColor c a) a).card ≤ Fintype.card V := card_le_univ _
  rw [extendColor_card] at hc
  rw [edgeCard_congr he] at h₁
  omega

def ticketEdge (p : Ticket c × Ticket c) : Sym2 V := s(p.1.2.val.val,p.2.2.val.val)

theorem ticketEdge_inj : Set.InjOn (ticketEdge c) (badTickets c : Set (Ticket c × Ticket c)) := by
  intro p hp q hq he
  have p_lt := (mem_filter.mp hp).2.1
  have q_lt := (mem_filter.mp hq).2.1
  have hEq (x y : Ticket c) (he : x.2.val.val=y.2.val.val) : x=y := by
    have hx := in_slots.mp (mem_filter.mp x.2.property).1
    have hy := in_slots.mp (mem_filter.mp y.2.property).1
    have h' : x.2.val=y.2.val := Subtype.ext he
    have h'' : x.1=y.1 := Subtype.ext (hx.symm.trans ((congrArg c h').trans hy))
    cases x
    cases y
    cases h''
    congr
    exact Subtype.ext h'
  change s(p.1.2.val.val,p.2.2.val.val)=s(q.1.2.val.val,q.2.2.val.val) at he
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Prod.ext (hEq _ _ h₁) (hEq _ _ h₂)
  rw [hEq _ _ h₁,hEq _ _ h₂] at p_lt
  exact (lt_asymm q_lt p_lt).elim

theorem gap_count (hc : ¬G.Colorable k) (hf : G.CliqueFree (k+1))
    (a b : Large c) (hab : a.val<b.val)
    (hMin : ∀ i j : Large c, i.val<j.val →
      (Eligible G c a).card*(Eligible G c b).card ≤ (Eligible G c i).card*(Eligible G c j).card) :
    G.edgeFinset.card+(slots c b).card ≤ (completeColors (extendColor c a)).edgeFinset.card+1 := by
  classical
  let A := slots c a \ Eligible G c a
  let B := slots c b \ Eligible G c b
  let D := A ∪ B
  have hdj : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have h₀ := in_slots.mp (mem_sdiff.mp hx).1
    have h₁ := in_slots.mp (mem_sdiff.mp hy).1
    exact hab.ne (h₀.symm.trans h₁)
  have hOld (x : Old) (hx : x ∈ D) : x.val ∉ Singles c := by
    by_contra he
    have hs := in_singles.mp he
    rcases mem_union.mp hx with hx|hx
    · rw [in_slots.mp (mem_sdiff.mp hx).1] at hs
      exact (Nat.ne_of_gt a.property) hs
    rw [in_slots.mp (mem_sdiff.mp hx).1] at hs
    exact (Nat.ne_of_gt b.property) hs
  have hMissing (x : Old) (hx : x ∈ D) : ∃ y ∈ Singles c, ¬G.Adj x.val y := by
    rcases mem_union.mp hx with hx|hx
    · by_contra! hn
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
    by_contra! hn
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
  let y (x : Old) := if hx : x ∈ D then Classical.choose (hMissing x hx) else v
  have hy (x : Old) (hx : x ∈ D) : y x ∈ Singles c ∧ ¬G.Adj x.val (y x) := by
    rw [show y x = Classical.choose (hMissing x hx) from dif_pos hx]
    exact Classical.choose_spec (hMissing x hx)
  let E := D.image (fun x => s(x.val,y x))
  let F := (badTickets c).image (ticketEdge c)
  have hE : E.card=D.card := by
    apply card_image_of_injOn
    intro x hx z hz he
    rcases Sym2.eq_iff.mp he with ⟨h₁,_⟩|⟨h₁,_⟩
    · exact Subtype.ext h₁
    exact (hOld x hx (h₁.symm ▸ (hy z hz).1)).elim
  have hF : F.card=(badTickets c).card := card_image_of_injOn (ticketEdge_inj c)
  have hSubE : E ⊆ (filledAround c).edgeFinset \ G.edgeFinset := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hy',hh⟩ := hy x hx
    refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr ?_,fun hg => hh (mem_edgeFinset.mp hg)⟩
    change (filledAround c).Adj x.val (y x)
    by_cases hyv : y x=v
    · simp [filledAround,x.property,hyv]
    have hy₀ := in_singles.mp (show (⟨y x,hyv⟩ : Old).val ∈ Singles c from hy')
    have hd (i : Large c) (hx' : x ∈ slots c i) : c x ≠ c ⟨y x,hyv⟩ := by
      have hc' := in_slots.mp hx'
      intro he
      rw [← he,hc'] at hy₀
      have := i.property
      omega
    rcases mem_union.mp hx with hx|hx
    · simpa [filledAround,x.property,hyv] using hd a (mem_sdiff.mp hx).1
    simpa [filledAround,x.property,hyv] using hd b (mem_sdiff.mp hx).1
  have hSubF : F ⊆ (filledAround c).edgeFinset \ G.edgeFinset := by
    intro e he
    obtain ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hp',hf'⟩ := (mem_filter.mp hp).2
    refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr ?_,fun he => hf' (mem_edgeFinset.mp he)⟩
    change (filledAround c).Adj x.val.val y.val.val
    have hx := in_slots.mp (mem_filter.mp x.property).1
    have hy := in_slots.mp (mem_filter.mp y.property).1
    simp [filledAround,x.val.property,y.val.property,hx,hy,hp'.ne]
  have hDis : Disjoint E F := by
    apply disjoint_left.mpr
    intro e he hf'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨⟨⟨i,z⟩,⟨j,w⟩⟩,hp,he⟩ := mem_image.mp hf'
    have hz : z.val.val ∉ Singles c := by
      intro h
      have h' := in_singles.mp h
      rw [in_slots.mp (mem_filter.mp z.property).1] at h'
      have := i.property
      omega
    have hw : w.val.val ∉ Singles c := by
      intro h
      have h' := in_singles.mp h
      rw [in_slots.mp (mem_filter.mp w.property).1] at h'
      have := j.property
      omega
    change s(z.val.val,w.val.val)=s(x.val,y x) at he
    rcases Sym2.eq_iff.mp he with ⟨_,h₀⟩|⟨h₀,_⟩
    · exact hw (h₀.symm ▸ (hy x hx).1)
    exact hz (h₀.symm ▸ (hy x hx).1)
  have hSize := card_le_card (union_subset hSubE hSubF)
  rw [card_union_of_disjoint hDis,hE,hF,card_union_of_disjoint hdj,
    card_sdiff_of_subset (edgeFinset_mono (filledAround_mono c))] at hSize
  have hA := card_sdiff_add_card_eq_card (filter_subset _ _ : Eligible G c a ⊆ slots c a)
  have hB := card_sdiff_add_card_eq_card (filter_subset _ _ : Eligible G c b ⊆ slots c b)
  have hT := ticket_cost c hc hf a b hMin
  have hA' := card_pos.mpr (eligible_nonempty hc c a a.property)
  have hB' := card_pos.mpr (eligible_nonempty hc c b b.property)
  have hP : (Eligible G c a).card+(Eligible G c b).card ≤
      (Eligible G c a).card*(Eligible G c b).card+1 := by
    have h := Nat.zero_le (((Eligible G c a).card-1)*((Eligible G c b).card-1))
    have h₁ := Nat.sub_add_cancel (show 1 ≤ (Eligible G c a).card from hA')
    have h₂ := Nat.sub_add_cancel (show 1 ≤ (Eligible G c b).card from hB')
    nlinarith only [h₁,h₂,h]
  have hG := card_le_card (edgeFinset_mono (filledAround_mono c))
  have hMargin := complete_margin (⇑c) a
  change A.card+(Eligible G c a).card=(slots c a).card at hA
  change B.card+(Eligible G c b).card=(slots c b).card at hB
  omega

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k : ℕ} {v : V}

theorem allSlots_total (c : V → Fin k) : ∑ i, (allSlots c i).card=Fintype.card V := by
  have h : Set.MapsTo c ↑(univ : Finset V) ↑(univ : Finset (Fin k)) := fun x _ => mem_univ (c x)
  exact (card_eq_sum_card_fiberwise h).symm.trans card_univ

theorem donor (c : V → Fin k) (b : Fin k) (hb : (allSlots c b).card < Fintype.card V/k) :
    ∃ i : Fin k, Fintype.card V/k < (allSlots c i).card := by
  by_contra! h
  have h₀ := sum_lt_sum (s:=univ) (f:=fun i => (allSlots c i).card)
    (g:=fun _ => Fintype.card V/k) (fun i _ => h i) ⟨b,mem_univ _,hb⟩
  rw [allSlots_total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h₀
  exact (Nat.not_lt_of_ge (Nat.mul_div_le (Fintype.card V) k) h₀)

theorem move_increase (c : V → Fin k) (b : Fin k) (x : V)
    (hc : (allSlots c b).card+2 ≤ (allSlots c (c x)).card) :
    let f := Function.update c x b
    (allSlots f b).card=(allSlots c b).card+1 ∧
      (completeColors c).edgeFinset.card+1 ≤ (completeColors f).edgeFinset.card := by
  let f := Function.update c x b
  have hb : c x ≠ b := fun he => by rw [he] at hc; omega
  have hEq : allSlots f b=insert x (allSlots c b) := by
    ext y
    by_cases hy : y=x
    · subst y
      simp [allSlots,f]
    simp [allSlots,f,hy]
  have hCard : (allSlots f b).card=(allSlots c b).card+1 := by
    rw [hEq,card_insert_of_notMem (by simpa [allSlots] using hb)]
  have h₁ := split_at (completeColors c) x
  have h₂ := split_at (completeColors f) x
  have hSame : (completeColors c).induce ({x}ᶜ : Set V)=(completeColors f).induce ({x}ᶜ : Set V) := by
    ext y z
    have hy : (y : V) ≠ x := y.property
    have hz : (z : V) ≠ x := z.property
    change (completeColors c).Adj y z ↔ (completeColors f).Adj y z
    rw [completeColors_adj,completeColors_adj]
    simp [f,Function.update_of_ne hy,Function.update_of_ne hz]
  have hS := edgeCard_congr hSame
  have hδ : (completeColors c).degree x+1 ≤ (completeColors f).degree x := by
    rw [completeColors_degree,completeColors_degree,show f x=b from Function.update_self _ _ _,hCard]
    have hCap := card_le_univ (allSlots c (c x))
    omega
  change (allSlots f b).card=(allSlots c b).card+1 ∧ (completeColors c).edgeFinset.card+1 ≤ (completeColors f).edgeFinset.card
  exact ⟨hCard,by omega⟩

theorem complete_deficit (hk : 0 < k) (b : Fin k) (c : V → Fin k) :
    (completeColors c).edgeFinset.card+(Fintype.card V/k-(allSlots c b).card) ≤
      edgesTuran (Fintype.card V) k := by
  let q := Fintype.card V/k
  have main (m : ℕ) : ∀ (c : V → Fin k), q-(allSlots c b).card=m →
      (completeColors c).edgeFinset.card+m ≤ edgesTuran (Fintype.card V) k := by
    induction m with
    | zero =>
      intro c _
      rw [Nat.add_zero]
      exact (turan_unique hk (completeColors_free c)).1
    | succ m ih =>
      intro c hm
      obtain ⟨i,hi⟩ := donor c b (show (allSlots c b).card<q by omega)
      have hi' := hi
      change q < (allSlots c i).card at hi'
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (allSlots c i).card by omega)
      have hcol : c x=i := (mem_filter.mp hx).2
      have h₂ : (allSlots c b).card+2 ≤ (allSlots c (c x)).card := by rw [hcol]; omega
      obtain ⟨hCard,hGrow⟩ := move_increase c b x h₂
      have h := ih (Function.update c x b) (by rw [hCard]; omega)
      omega
  exact main _ c rfl

theorem extending_other_card (c : {x : V // x ≠ v} → Fin k) {i j : Fin k} (hij : i≠j) :
    (allSlots (extendColor c i) j).card=(slots c j).card := by
  have h : allSlots (extendColor c i) j=(slots c j).map (Function.Embedding.subtype _) := by
    ext x
    by_cases hx : x=v
    · subst x
      simp [allSlots,extendColor,hij]
    simp only [allSlots,mem_filter,mem_univ,true_and,extendColor,dif_neg hx,mem_map,
      Function.Embedding.subtype_apply,in_slots]
    exact ⟨fun h => ⟨⟨x,hx⟩,h,rfl⟩,fun ⟨y,hy,he⟩ => (Subtype.ext he : y=⟨x,hx⟩) ▸ hy⟩
  rw [h,card_map]

theorem critical_bound (hk : 2 ≤ k) (hf : G.CliqueFree (k+1)) (hc : ¬G.Colorable k)
    (hv : (G.induce ({v}ᶜ : Set V)).Colorable k) :
    G.edgeFinset.card+Fintype.card V/k ≤ edgesTuran (Fintype.card V) k+1 := by
  obtain ⟨c⟩ := hv
  obtain ⟨a,b,hab,hMin⟩ := ticket_minimum c hc hf
  have hGap := gap_count c hc hf a b hab hMin
  have h := complete_deficit (by omega : 0<k) b (extendColor (⇑c) a)
  rw [extending_other_card (⇑c) hab.ne] at h
  omega

theorem brouwer_upper (hk : 2 ≤ k) (hn : 2*k ≤ Fintype.card V)
    (hf : G.CliqueFree (k+1)) (hc : ¬G.Colorable k) :
    G.edgeFinset.card+Fintype.card V/k ≤ edgesTuran (Fintype.card V) k+1 :=
  induction_reduction hk (fun _ _ _ _ _ _ h nh ⟨_,hv⟩ => critical_bound hk h nh hv) V G hn hf hc

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {k : ℕ}

structure Switch (c : V → Fin k) where
  x : V
  a : V
  a' : V
  b : V
  b' : V
  ax : c a=c x
  a'x : c a'=c x
  bb' : c b'=c b
  diff : c x ≠ c b
  ne₁ : x ≠ a
  ne₂ : x ≠ a'
  ne₃ : a ≠ a'
  ne₄ : b ≠ b'

namespace Switch
variable {c : V → Fin k} (d : Switch c)

def dropped : Finset (Sym2 V) :=
  (((allSlots c (c d.b)).erase d.b).image fun y => s(d.x,y)) ∪ {s(d.a,d.b)}

def graph : SimpleGraph V := (completeColors c).deleteEdges (d.dropped : Set (Sym2 V)) ⊔ edge d.x d.a
instance : DecidableRel d.graph.Adj := fun _ _ => by unfold graph; infer_instance

theorem a_ne_b : d.a ≠ d.b := fun he => d.diff (d.ax.symm.trans (congrArg c he))

theorem dropped_edges (x y : V) : s(x,y) ∈ d.dropped ↔
    (x=d.x ∧ c y=c d.b ∧ y≠d.b) ∨ (y=d.x ∧ c x=c d.b ∧ x≠d.b) ∨
    (x=d.a ∧ y=d.b) ∨ (x=d.b ∧ y=d.a) := by
  simp only [dropped,mem_union,mem_image,mem_erase,allSlots,mem_filter,mem_univ,true_and,mem_singleton,Sym2.eq_iff]
  constructor
  · rintro (⟨z,⟨hn,he⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl ⟨rfl,he,hn⟩
    · exact Or.inr (Or.inl ⟨rfl,he,hn⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  rintro (⟨rfl,hb,hn⟩|⟨rfl,hb,hn⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Or.inl ⟨y,⟨hn,hb⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact Or.inl ⟨x,⟨hn,hb⟩,Or.inr ⟨rfl,rfl⟩⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem adj_graph {x y : V} : d.graph.Adj x y ↔
    (c x ≠ c y ∧ s(x,y) ∉ d.dropped) ∨
      ((x=d.x ∧ y=d.a) ∨ (x=d.a ∧ y=d.x)) := by
  rw [graph,sup_adj,deleteEdges_adj,completeColors_adj]
  simp only [edge_adj,Finset.mem_coe]
  constructor
  · rintro (h|⟨h,_⟩)
    · exact Or.inl h
    exact Or.inr h
  rintro (h|h)
  · exact Or.inl h
  apply Or.inr
  refine ⟨h,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d.ne₁
  exact d.ne₁.symm

theorem drop_sub : d.dropped ⊆ (completeColors c).edgeFinset := by
  intro E
  refine E.ind ?_
  intro x y he
  rw [mem_edgeFinset,mem_edgeSet,completeColors_adj]
  rcases (d.dropped_edges x y).mp he with ⟨rfl,hb,_⟩|⟨rfl,hb,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [hb] using d.diff
  · simpa only [hb] using d.diff.symm
  · simpa only [d.ax] using d.diff
  simpa only [d.ax] using d.diff.symm

theorem dropped_count : d.dropped.card=(allSlots c (c d.b)).card := by
  have hx : d.x ∉ allSlots c (c d.b) := fun h => d.diff (mem_filter.mp h).2
  have hI : Set.InjOn (fun y => s(d.x,y)) ↑((allSlots c (c d.b)).erase d.b) := by
    intro y hy z hz he
    rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨rfl,rfl⟩
    · exact h
    rfl
  have hd : s(d.a,d.b) ∉ ((allSlots c (c d.b)).erase d.b).image (fun y => s(d.x,y)) := by
    intro h
    obtain ⟨y,_,he⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp he with ⟨hn,_⟩|⟨hn,_⟩
    · exact d.ne₁ hn
    exact d.diff (congrArg c hn)
  rw [dropped,union_singleton,card_insert_of_notMem hd,card_image_of_injOn hI,card_erase_add_one]
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem edge_count :
    d.graph.edgeFinset.card+(allSlots c (c d.b)).card=(completeColors c).edgeFinset.card+1 := by
  have he : ¬((completeColors c).deleteEdges ↑d.dropped).Adj d.x d.a := by
    rw [deleteEdges_adj,completeColors_adj,d.ax]
    simp
  have hSame : d.graph=(completeColors c).deleteEdges ↑d.dropped ⊔ edge d.x d.a := rfl
  have hCount := card_edgeFinset_sup_edge ((completeColors c).deleteEdges ↑d.dropped) he d.ne₁
  rw [edgeFinset_deleteEdges,card_sdiff_of_subset d.drop_sub,d.dropped_count] at hCount
  rw [edgeCard_natCard] at hCount
  rw [edgeCard_natCard,hSame,hCount]
  have h := card_le_card d.drop_sub
  rw [d.dropped_count] at h
  omega

theorem free : d.graph.CliqueFree (k+1) := by
  intro S h
  have hNo (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hne : x≠y) (he : c x=c y) :
      (x=d.x ∧ y=d.a) ∨ (x=d.a ∧ y=d.x) :=
    (d.adj_graph.mp (h.1 hx hy hne)).resolve_left (fun hh => hh.1 he)
  have hv : d.x ∈ S := by
    by_contra hn
    have hi : Set.InjOn c ↑S := by
      intro x hx y hy he
      by_contra hne
      rcases hNo x y hx hy hne he with ⟨rfl,_⟩|⟨_,rfl⟩ <;> contradiction
    have hS := card_le_univ (S.image c)
    rw [card_image_of_injOn hi,h.2,Fintype.card_fin] at hS
    omega
  have hA : d.a ∈ S := by
    by_contra hn
    have hi : Set.InjOn c ↑S := by
      intro x hx y hy he
      by_contra hne
      rcases hNo x y hx hy hne he with ⟨_,rfl⟩|⟨rfl,_⟩ <;> contradiction
    have hS := card_le_univ (S.image c)
    rw [card_image_of_injOn hi,h.2,Fintype.card_fin] at hS
    omega
  have hInj : Set.InjOn c ↑(S.erase d.x) := by
    intro x hx y hy he
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    obtain ⟨hn',hy⟩ := mem_erase.mp hy
    by_contra hne
    rcases hNo x y hx hy hne he with ⟨rfl,_⟩|⟨_,rfl⟩ <;> contradiction
  have hAll : (S.erase d.x).image c=univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hInj,card_erase_of_mem hv,h.2,Fintype.card_fin]
    omega
  obtain ⟨w,hw,heq⟩ := mem_image.mp (show c d.b ∈ (S.erase d.x).image c by simp [hAll])
  obtain ⟨hn,hs⟩ := mem_erase.mp hw
  have hy := d.adj_graph.mp (h.1 hv hs hn.symm)
  have he : w=d.b := by
    by_contra hne
    rcases hy with ⟨_,hh⟩|⟨_,rfl⟩|⟨he,_⟩
    · exact hh ((d.dropped_edges _ _).mpr (Or.inl ⟨rfl,heq,hne⟩))
    · exact d.diff (d.ax.symm.trans heq)
    exact d.ne₁ he
  subst w
  rcases d.adj_graph.mp (h.1 hA hs d.a_ne_b) with ⟨_,hh⟩|⟨he,_⟩|⟨_,he⟩
  · exact hh ((d.dropped_edges _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  · exact d.ne₁ he.symm
  exact d.diff (congrArg c he.symm)

def pentagon (i : Fin 5) : V := (![d.x,d.a,d.b',d.a',d.b] : Fin 5 → V) i
def step5 : Fin 5 → Fin 5 := ![1,2,3,4,0]

theorem pentagon_edges (i : Fin 5) : d.graph.Adj (d.pentagon i) (d.pentagon (step5 i)) := by
  have x_b : d.x ≠ d.b := fun h => d.diff (congrArg c h)
  have x_b' : d.x ≠ d.b' := fun h => d.diff ((congrArg c h).trans d.bb')
  have a_b' : d.a ≠ d.b' := fun h => d.diff (d.ax.symm.trans ((congrArg c h).trans d.bb'))
  have a'_b : d.a' ≠ d.b := fun h => d.diff (d.a'x.symm.trans (congrArg c h))
  have a'_b' : d.a' ≠ d.b' := fun h => d.diff (d.a'x.symm.trans ((congrArg c h).trans d.bb'))
  fin_cases i <;> rw [adj_graph,d.dropped_edges]
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  all_goals simp [pentagon,step5,d.ax,d.a'x,d.bb',d.diff,d.diff.symm,d.ne₁,d.ne₁.symm,
    d.ne₂.symm,d.ne₃.symm,d.ne₄.symm,d.a_ne_b,d.a_ne_b.symm,x_b.symm,x_b'.symm,a_b'.symm, *]

theorem outside_pentagon (u : V) (hx : c u≠c d.x) (hb : c u≠c d.b) (i : Fin 5) :
    d.graph.Adj u (d.pentagon i) := by
  have hU₁ : u≠d.x := fun he => hx (congrArg c he)
  have hU₂ : u≠d.a := fun he => hx ((congrArg c he).trans d.ax)
  have hU₃ : u≠d.a' := fun he => hx ((congrArg c he).trans d.a'x)
  have hU₄ : u≠d.b := fun he => hb (congrArg c he)
  have hU₅ : u≠d.b' := fun he => hb ((congrArg c he).trans d.bb')
  fin_cases i <;> rw [adj_graph,d.dropped_edges] <;>
    simp [pentagon,d.ax,d.a'x,d.bb', *]

theorem outside_adj (u w : V) (hx : c u≠c d.x) (hb : c u≠c d.b) (hw : c w≠c d.x)
    (hne : c u≠c w) : d.graph.Adj u w := by
  apply d.adj_graph.mpr
  refine Or.inl ⟨hne,?_⟩
  rw [d.dropped_edges]
  have h₁ : u≠d.x := fun he => hx (congrArg c he)
  have h₂ : w≠d.x := fun he => hw (congrArg c he)
  have h₃ : u≠d.a := fun he => hx ((congrArg c he).trans d.ax)
  have h₄ : u≠d.b := fun he => hb (congrArg c he)
  simp [h₁,h₂,h₃,h₄]

theorem noncolor (sur : Function.Surjective c) : ¬d.graph.Colorable k := by
  classical
  rintro ⟨f⟩
  let I := (univ.erase (c d.x)).erase (c d.b)
  let u := fun i => Classical.choose (sur i)
  have hu (i : Fin k) : c (u i)=i := Classical.choose_spec (sur i)
  have hI : I.card=k-2 := by
    unfold I
    rw [card_erase_of_mem (mem_erase.mpr ⟨d.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have hk : 2 ≤ k := by have := card_pair d.diff; have := card_le_univ ({c d.x,c d.b} : Finset (Fin k)); simpa [card_pair d.diff] using this
  let C := I.image (fun i => f (u i))
  have hc : C.card=k-2 := by
    rw [← hI]
    apply card_image_of_injOn
    intro i hi j hj he
    change i ∈ I at hi
    change j ∈ I at hj
    have hib := (mem_erase.mp hi).1
    have hix := (mem_erase.mp (mem_erase.mp hi).2).1
    have hjx := (mem_erase.mp (mem_erase.mp hj).2).1
    by_contra hn
    apply f.valid (d.outside_adj (u i) (u j) (by rwa [hu]) (by rwa [hu]) (by rwa [hu]) (by rwa [hu,hu])) he
  have hC (i : Fin 5) : f (d.pentagon i) ∈ (univ : Finset (Fin k)) \ C := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hm
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    have hbx := (mem_erase.mp (mem_erase.mp hj).2).1
    have hby := (mem_erase.mp hj).1
    exact f.valid (d.outside_pentagon (u j) (by rwa [hu]) (by rwa [hu]) i) he
  have hN : Fintype.card ↥((univ : Finset (Fin k)) \ C)=2 := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc]
    omega
  let eqv := Fintype.equivFinOfCardEq hN
  have h5 : ∀ u : Fin 5 → Fin 2, ∃ i, u i=u (step5 i) := by decide
  obtain ⟨i,he⟩ := h5 (fun i => eqv ⟨f (d.pentagon i),hC i⟩)
  exact f.valid (d.pentagon_edges i) (congrArg Subtype.val (eqv.injective he))

end Switch

theorem residue_capacity {n j : ℕ} (hk : 0<k) (hj : j<k) (hR : n%k ≤ j) :
    ((univ : Finset (Fin n)).filter (fun x => x.val%k=j)).card=n/k := by
  classical
  let f (i : Fin (n/k)) : Fin n := ⟨j+k*i.val,by
    have h := Nat.mul_le_mul_left k (show i.val+1≤n/k from i.isLt)
    have := Nat.mul_div_le n k
    nlinarith only [h,this,hj]⟩
  have hf : Function.Injective f := by
    intro i l he
    apply Fin.ext
    have hh : j+k*i.val=j+k*l.val := congrArg Fin.val he
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel hh)
  have hI : ((univ : Finset (Fin n)).filter (fun x => x.val%k=j))=univ.image f := by
    ext x
    constructor
    · intro hx
      have h := (mem_filter.mp hx).2
      have he := Nat.div_add_mod x.val k
      rw [h] at he
      have hi : x.val/k < n/k := by
        by_contra! hi
        have h₀ := Nat.mul_le_mul_left k hi
        have h₁ := Nat.div_add_mod n k
        have h₂ := x.isLt
        omega
      exact mem_image.mpr ⟨⟨x.val/k,hi⟩,mem_univ _,Fin.ext (add_comm _ _ |>.trans he)⟩
    intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (j+k*i.val)%k=j
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  rw [hI,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

theorem brouwer_lower {n : ℕ} (hk : 2≤k) (hn : 2*k+1≤n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.CliqueFree (k+1) ∧
      ¬ G.Colorable k ∧ G.edgeFinset.card+n/k=edgesTuran n k+1 := by
  let j := if n%k=0 then 1 else n%k
  have hk' : 0<k := by omega
  have hj : j<k := by unfold j; split <;> first | omega | exact Nat.mod_lt _ hk'
  have hj₀ : 0<j := by unfold j; split <;> omega
  have hj₁ : n%k≤j := by unfold j; split <;> omega
  let c (x : Fin n) : Fin k := ⟨x.val%k,Nat.mod_lt _ hk'⟩
  let d : Switch c :=
    ⟨⟨0,by omega⟩,⟨k,by omega⟩,⟨2*k,by omega⟩,⟨j,by omega⟩,⟨j+k,by omega⟩,
      by ext; simp [c],by ext; simp [c],by ext; simp [c,Nat.add_mod_right],
      by intro h; have he := congrArg Fin.val h; simp [c,Nat.mod_eq_of_lt hj] at he; omega,
      by intro h; have he := congrArg Fin.val h; simp at he; omega,
      by intro h; have he := congrArg Fin.val h; simp at he; omega,
      by intro h; have he := congrArg Fin.val h; simp at he; omega,
      by intro h; have he := congrArg Fin.val h; simp at he; omega⟩
  have ht : completeColors c=turanGraph n k := by
    ext x y
    rw [completeColors_adj,turanGraph_adj]
    exact ⟨fun h e => h (Fin.ext e),fun h e => h (congrArg Fin.val e)⟩
  have hSlots : (allSlots c (c d.b)).card=n/k := by
    have hEq : allSlots c (c d.b)=(univ : Finset (Fin n)).filter (fun x => x.val%k=j) := by
      ext x
      simp [allSlots,d,c,Fin.ext_iff,Nat.mod_eq_of_lt hj]
    rw [hEq]
    exact residue_capacity hk' hj hj₁
  refine ⟨d.graph,inferInstance,d.free,d.noncolor ?_,?_⟩
  · intro i
    exact ⟨⟨i.val,i.isLt.trans (by omega)⟩,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  have h := d.edge_count
  rwa [hSlots,edgeCard_congr ht] at h

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {n k : ℕ}

def brouwerTarget (n k : ℕ) := edgesTuran n k-n/k+1

theorem noncolor_edge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hk : 0<k) (hc : ¬G.Colorable k) :
    0 < G.edgeFinset.card := by
  by_contra! he
  have hEmpty := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
  apply hc
  refine ⟨Coloring.mk (fun _ => ⟨0,hk⟩) ?_⟩
  intro x y h _
  have hm : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr h
  rw [hEmpty] at hm
  exact notMem_empty _ hm

theorem brouwer (hk : 2≤k) (hn : 2*k+1≤n) :
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree (k+1) → ¬G.Colorable k → G.edgeFinset.card ≤ brouwerTarget n k) ∧
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.CliqueFree (k+1) ∧
      ¬G.Colorable k ∧ G.edgeFinset.card=brouwerTarget n k := by
  obtain ⟨G,inst,hf,hc,he⟩ := brouwer_lower hk hn
  have h := noncolor_edge (by omega) hc
  have hq : n/k ≤ edgesTuran n k := by omega
  refine ⟨?_,⟨G,inst,hf,hc,?_⟩⟩
  · intro H _ hF hC
    have h := brouwer_upper (G:=H) hk (by simpa using (show 2*k≤n by omega)) hF hC
    rw [Fintype.card_fin] at h
    unfold brouwerTarget
    omega
  unfold brouwerTarget
  omega

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k p : ℕ}

def localNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  S.filter (G.Adj x)

def jointNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  univ.filter (fun x => ∀ y ∈ S, G.Adj x y)

def BookFree (G : SimpleGraph V) [DecidableRel G.Adj] (k p : ℕ) :=
  ∀ S : Finset V, G.IsNClique k S → (jointNeighbors G S).card < p

theorem bookfree_of_cliquefree (hp : 0 < p) (h : G.CliqueFree (k+1)) : BookFree G k p := by
  intro S hS
  suffices he : jointNeighbors G S=∅ by rw [he,card_empty]; exact hp
  apply eq_empty_of_forall_notMem
  intro x hx
  have hx' := (mem_filter.mp hx).2
  have hn : x ∉ S := fun h => G.loopless x (hx' _ h)
  apply h (insert x S)
  refine ⟨?_,by rw [card_insert_of_notMem hn,hS.2]⟩
  intro y hy z hz hne
  change y ∈ insert x S at hy
  change z ∈ insert x S at hz
  by_cases hey : y=x
  · subst y
    exact hx' z ((mem_insert.mp hz).resolve_left hne.symm)
  by_cases hez : z=x
  · subst z
    exact (hx' y ((mem_insert.mp hy).resolve_left hey)).symm
  exact hS.1 ((mem_insert.mp hy).resolve_left hey) ((mem_insert.mp hz).resolve_left hez) hne

theorem bookfree_induce (h : BookFree G k p) (A : Finset V) :
    BookFree (G.induce (A : Set V)) k p := by
  intro S hS
  let e := Function.Embedding.subtype (· ∈ A)
  have hC : G.IsNClique k (S.map e) := by
    refine ⟨?_,by rw [card_map,hS.2]⟩
    intro x hx y hy hne
    change x ∈ S.map e at hx
    change y ∈ S.map e at hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    exact hS.1 hu hw (fun hh => hne (congrArg e hh))
  have hsub : (jointNeighbors (G.induce (A : Set V)) S).map e ⊆ jointNeighbors G (S.map e) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp hu).2 w hw
  have h₁ := card_le_card hsub
  rw [card_map] at h₁
  exact h₁.trans_lt (h _ hC)

theorem finsetCardOnSet (S : Finset V) : Fintype.card ↥(S : Set V)=S.card := by
  rw [← Set.toFinset_card]
  simp

theorem rest_card (S : Finset V) : Fintype.card ↥((univ : Finset V) \ S)=Fintype.card V-S.card := by
  rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]

theorem edge_split_set (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    let U := univ \ S
    G.edgeFinset.card =
      (G.induce (U : Set V)).edgeFinset.card+(G.induce (S : Set V)).edgeFinset.card+
      ∑ x ∈ U,(localNeighbors G S x).card := by
  classical
  let U := (univ : Finset V) \ S
  let A := G.edgeFinset ∩ U.sym2
  let B := G.edgeFinset ∩ S.sym2
  let C := (U ×ˢ S).filter (fun z : V × V => G.Adj z.1 z.2)
  let X := C.image (fun z => s(z.1,z.2))
  have hm {x : V} : x ∈ U ↔ x∉S := by simp [U]
  have ha (x y : V) : s(x,y) ∈ A ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U := by
    simp [A,mem_edgeSet]
  have hb (x y : V) : s(x,y) ∈ B ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
    simp [B,mem_edgeSet]
  have hx (x y : V) : s(x,y) ∈ X ↔ G.Adj x y ∧
      ((x ∈ U ∧ y ∈ S) ∨ (x ∈ S ∧ y ∈ U)) := by
    constructor
    · intro he
      obtain ⟨⟨a,b⟩,h,he⟩ := mem_image.mp he
      obtain ⟨h₀,h₁⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp h₀
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨h₁,Or.inl ⟨ha,hb⟩⟩
      exact ⟨h₁.symm,Or.inr ⟨hb,ha⟩⟩
    rintro ⟨he,h|h⟩
    · exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr h,he⟩,rfl⟩
    exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨h.2,h.1⟩,he.symm⟩,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
  have hEq : G.edgeFinset=A ∪ B ∪ X := by
    ext E
    refine E.ind ?_
    intro x y
    rw [mem_edgeFinset,mem_edgeSet,mem_union,mem_union,ha,hb,hx]
    simp only [hm]
    tauto
  have hD : Disjoint A B := by
    apply disjoint_left.mpr
    intro e
    refine e.ind ?_
    intro x y h₁ h₂
    exact (hm.mp ((ha _ _).mp h₁).2.1) ((hb _ _).mp h₂).2.1
  have hD' : Disjoint (A ∪ B) X := by
    apply disjoint_left.mpr
    intro e
    refine e.ind ?_
    intro x y h₁ h₂
    rw [mem_union,ha,hb,hm,hm] at h₁
    rw [hx,hm,hm] at h₂
    tauto
  have hC : X.card=C.card := by
    apply card_image_of_injOn
    intro x hx' y hy' he
    rcases Sym2.eq_iff.mp he with ⟨h,h'⟩|⟨h,h'⟩
    · exact Prod.ext h h'
    have h₁ := (mem_product.mp (mem_filter.mp hx').1).1
    have h₂ := (mem_product.mp (mem_filter.mp hy').1).2
    exact (hm.mp h₁ (h.symm ▸ h₂)).elim
  have hA : A.card=(G.induce (U : Set V)).edgeFinset.card := by
    symm
    have h := congrArg card (G.map_edgeFinset_induce (s:=(U : Set V)))
    rw [card_map] at h
    rw [edgeCard_natCard] at h ⊢
    refine h.trans ?_
    congr 1
    ext E
    refine E.ind ?_
    intro x y
    simp [A]
  have hB : B.card=(G.induce (S : Set V)).edgeFinset.card := by
    symm
    have h := congrArg card (G.map_edgeFinset_induce (s:=(S : Set V)))
    rw [card_map] at h
    rw [edgeCard_natCard] at h ⊢
    refine h.trans ?_
    congr 1
    ext E
    refine E.ind ?_
    intro x y
    simp [B]
  have hSum : C.card=∑ x ∈ U,(localNeighbors G S x).card := by
    unfold C
    rw [card_filter,sum_product]
    apply sum_congr rfl
    intro x _
    rw [localNeighbors,card_filter]
  rw [hEq,card_union_of_disjoint hD',card_union_of_disjoint hD,hA,hB,hC,hSum]

theorem clique_book_bound (h : BookFree G k p) {S : Finset V} (hS : G.IsNClique (k+1) S) :
    G.edgeFinset.card ≤
      (G.induce ((univ \ S : Finset V) : Set V)).edgeFinset.card+
      (k-1)*(Fintype.card V-(k+1)) + ((k+1).choose 2+2*(k+1)*(p-2)) := by
  classical
  let U := (univ : Finset V) \ S
  let B (y : V) := jointNeighbors G (S.erase y) \ S
  let E := U.filter (fun x => k ≤ (localNeighbors G S x).card)
  have hSub : E ⊆ S.biUnion B := by
    intro x hx
    have h₀ : k ≤ (localNeighbors G S x).card := (mem_filter.mp hx).2
    obtain ⟨R,hR,hc⟩ := exists_subset_card_eq h₀
    have hR' : R ⊆ S := hR.trans (filter_subset _ _)
    have hh : (S \ R).card=1 := by rw [card_sdiff_of_subset hR',hS.2,hc]; omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S \ R).card by omega)
    have hy' := mem_sdiff.mp hy
    have hEq : S.erase y=R := by
      symm
      apply eq_of_subset_of_card_le
      · exact fun z hz => mem_erase.mpr ⟨fun he => hy'.2 (he ▸ hz),hR' hz⟩
      rw [card_erase_of_mem hy'.1,hS.2,hc]
      omega
    refine mem_biUnion.mpr ⟨y,hy'.1,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      (mem_sdiff.mp (mem_filter.mp hx).1).2⟩⟩
    intro z hz
    exact (mem_filter.mp (hR (hEq ▸ hz))).2
  have hB (y) (hy : y ∈ S) : (B y).card ≤ p-2 := by
    have hy' : y ∈ jointNeighbors G (S.erase y) := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro z hz
      exact hS.1 hy (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm
    have h' : G.IsNClique k (S.erase y) := ⟨(fun x hx z hz h =>
        hS.1 (erase_subset _ _ hx) (erase_subset _ _ hz) h),by
      rw [card_erase_of_mem hy,hS.2]; omega⟩
    have hB := h _ h'
    have hP := card_le_card (show B y ⊆ (jointNeighbors G (S.erase y)).erase y from fun z hz =>
      mem_erase.mpr ⟨fun he => (mem_sdiff.mp hz).2 (he.symm ▸ hy),(mem_sdiff.mp hz).1⟩)
    rw [card_erase_of_mem hy'] at hP
    omega
  have he := (card_le_card hSub).trans (card_biUnion_le.trans (sum_le_sum hB))
  rw [sum_const,smul_eq_mul,hS.2] at he
  have hn (x : V) (hx : x ∈ U) :
      (localNeighbors G S x).card ≤ k-1+(if x ∈ E then 2 else 0) := by
    split
    · have hP := card_le_card (filter_subset (G.Adj x) S)
      rw [hS.2] at hP
      exact hP.trans (by omega)
    rename_i hh
    have hNo : ¬k ≤ (localNeighbors G S x).card := fun h => hh (mem_filter.mpr ⟨hx,h⟩)
    omega
  have hSum := sum_le_sum hn
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at hSum
  have hEU : U.filter (· ∈ E)=E := by ext; simp [E]
  rw [hEU] at hSum
  have hU : U.card=Fintype.card V-(k+1) := by rw [card_sdiff_of_subset (subset_univ _),card_univ,hS.2]
  have hE := edge_split_set G S
  have hTop := card_le_card (edgeFinset_mono (show G.induce (S : Set V) ≤ ⊤ from le_top))
  have hSC : Fintype.card ↥(S : Set V)=S.card := by rw [← Set.toFinset_card]; simp
  rw [card_edgeFinset_top_eq_card_choose_two,hSC,hS.2] at hTop
  change G.edgeFinset.card= (G.induce (U : Set V)).edgeFinset.card+
    (G.induce (S : Set V)).edgeFinset.card + _ at hE
  rw [← hU,mul_comm _ U.card]
  nlinarith only [hE,hTop,hSum,Nat.mul_le_mul_right 2 he]

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k p n m : ℕ}

def bookExtra (k p : ℕ) := (k+1).choose 2+2*(k+1)*(p-2)
def bookStart (k p : ℕ) := k*bookExtra k p+k+1
def bookBuffer (k p : ℕ) := (bookStart k p)^2
def bookExactStart (k p : ℕ) := k*(bookExtra k p+bookBuffer k p)+(k-1)*(k+1)+2*k+1

theorem grouped_increment (hk : 0 < k) (m d : ℕ) :
    k*edgesTuran m k+d*(k-1)*m ≤ k*edgesTuran (m+d) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : k*((m+d)-(m+d)/k) ≥ (k-1)*(m+d) := by
      have hh := Nat.mul_div_le (m+d) k
      have h₁ := congrArg (k*·) (Nat.sub_add_cancel (Nat.div_le_self (m+d) k))
      have h₂ := congrArg (·*(m+d)) (Nat.sub_add_cancel (show 1≤k by omega))
      dsimp only at h₁ h₂
      nlinarith only [hh,h₁,h₂]
    have hl := Nat.mul_le_mul_left (k-1) (Nat.le_add_right m d)
    rw [show m+(d+1)=m+d+1 by omega,turan_increment hk,Nat.mul_add]
    nlinarith only [ih,hd,hl]

theorem book_uniform_bound (hk : 2 ≤ k) (h : BookFree G k p) :
    G.edgeFinset.card ≤ edgesTuran (Fintype.card V) k+bookBuffer k p := by
  let B := bookBuffer k p
  let N := bookStart k p
  let D := bookExtra k p
  have hAll (n : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=n → BookFree G k p → G.edgeFinset.card ≤ edgesTuran n k+B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ hn hf
      by_cases hSmall : n ≤ N
      · have hTop := card_le_card (edgeFinset_mono (show G ≤ ⊤ from le_top))
        rw [card_edgeFinset_top_eq_card_choose_two,hn] at hTop
        have hBound : n.choose 2 ≤ B := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hSmall _)
        exact hTop.trans (hBound.trans (Nat.le_add_left _ _))
      by_cases hFree : G.CliqueFree (k+1)
      · exact (by simpa only [hn] using (turan_unique (by omega : 0<k) hFree).1 :
          G.edgeFinset.card ≤ edgesTuran n k).trans (Nat.le_add_right _ _)
      obtain ⟨S,hS⟩ := not_forall.mp hFree
      push Not at hS
      let U := (univ : Finset V) \ S
      let T := G.induce (U : Set V)
      have hU : Fintype.card ↥U=n-(k+1) := by rw [rest_card,hn,hS.2]
      have h₀ := ih (n-(k+1)) (by unfold N bookStart at hSmall; omega) ↥U T hU (bookfree_induce hf U)
      have h₁ := clique_book_bound hf hS
      change G.edgeFinset.card ≤ T.edgeFinset.card+(k-1)*(Fintype.card V-(k+1))+D at h₁
      rw [hn] at h₁
      have h₂ := grouped_increment (by omega : 0<k) (n-(k+1)) (k+1)
      have hn' : k+1 ≤ n := by unfold N bookStart at hSmall; omega
      rw [Nat.sub_add_cancel hn'] at h₂
      have h₃ : k*D ≤ (k-1)*(n-(k+1)) := by
        have h' : k*D+(k+1) ≤ n := by
          change k*bookExtra k p+(k+1) ≤ n
          unfold N bookStart at hSmall
          omega
        have h'' := Nat.le_mul_of_pos_left (n-(k+1)) (show 0<k-1 by omega)
        omega
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0<k)
      nlinarith only [Nat.mul_le_mul_left k h₁,Nat.mul_le_mul_left k h₀,h₂,h₃]
  exact hAll _ V G rfl h

theorem book_clique_penalty (hk : 2≤k) (h : BookFree G k p) {S : Finset V}
    (hS : G.IsNClique (k+1) S) :
    k*G.edgeFinset.card+(k-1)*(Fintype.card V-(k+1)) ≤
      k*edgesTuran (Fintype.card V) k+k*(bookExtra k p+bookBuffer k p) := by
  let U := (univ : Finset V) \ S
  have hU : Fintype.card ↥(U : Set V)=Fintype.card V-(k+1) := by
    have he : Fintype.card ↥(U : Set V)=Fintype.card ↥U := Fintype.card_congr (Equiv.refl _)
    rw [he,rest_card,hS.2]
  have h₁ := book_uniform_bound hk (bookfree_induce h U)
  rw [hU] at h₁
  have h₂ := clique_book_bound h hS
  change G.edgeFinset.card ≤ (G.induce (U : Set V)).edgeFinset.card+(k-1)*(Fintype.card V-(k+1))+bookExtra k p at h₂
  have h₃ := grouped_increment (by omega : 0<k) (Fintype.card V-(k+1)) (k+1)
  have hCap : k+1 ≤ Fintype.card V := hS.2 ▸ card_le_univ S
  rw [Nat.sub_add_cancel hCap] at h₃
  nlinarith only [Nat.mul_le_mul_left k h₁,Nat.mul_le_mul_left k h₂,h₃]

theorem book_ordinary (hk : 2≤k) (h : BookFree G k p)
    (hn : bookExactStart k p ≤ Fintype.card V) :
    G.edgeFinset.card ≤ edgesTuran (Fintype.card V) k := by
  by_cases hFree : G.CliqueFree (k+1)
  · exact (turan_unique (by omega : 0<k) hFree).1
  obtain ⟨S,hS⟩ := not_forall.mp hFree
  push Not at hS
  have hP := book_clique_penalty hk h hS
  have hN : k*(bookExtra k p+bookBuffer k p) ≤ Fintype.card V-(k+1) := by
    have h := Nat.le_mul_of_pos_left (k+1) (show 0<k-1 by omega)
    unfold bookExactStart at hn
    omega
  have hN' := hN.trans (Nat.le_mul_of_pos_left _ (show 0<k-1 by omega))
  have hE : k*G.edgeFinset.card ≤ k*edgesTuran (Fintype.card V) k := by omega
  exact Nat.le_of_mul_le_mul_left hE (by omega)

theorem book_upper_large_clique (hk : 3 ≤ k) (h : BookFree G k p)
    (hn : bookExactStart k p ≤ Fintype.card V) (hc : ¬G.Colorable k) :
    G.edgeFinset.card+Fintype.card V/k ≤ edgesTuran (Fintype.card V) k+1 := by
  by_cases hFree : G.CliqueFree (k+1)
  · apply brouwer_upper (by omega) _ hFree hc
    unfold bookExactStart at hn
    omega
  obtain ⟨S,hS⟩ := not_forall.mp hFree
  push Not at hS
  have hP := book_clique_penalty (by omega) h hS
  have h₀ : k+1 ≤ Fintype.card V := hS.2 ▸ card_le_univ S
  have hN : k*(bookExtra k p+bookBuffer k p)+Fintype.card V ≤
      (k-1)*(Fintype.card V-(k+1)) := by
    have hh := Nat.le_mul_of_pos_left (Fintype.card V) (show 0<k-2 by omega)
    have h₁ := congrArg ((k-1)*·) (Nat.sub_add_cancel h₀)
    have h₂ := congrArg (·*Fintype.card V) (Nat.sub_add_cancel (show 1≤k-1 by omega))
    have h₃ : k*(bookExtra k p+bookBuffer k p)+(k-1)*(k+1) ≤ Fintype.card V := by
      unfold bookExactStart at hn
      omega
    dsimp only at h₁ h₂
    rw [show k-1-1=k-2 by omega] at h₂
    nlinarith only [h₁,h₂,h₃,hh]
  have h := Nat.mul_div_le (Fintype.card V) k
  have hE : k*(G.edgeFinset.card+Fintype.card V/k) ≤ k*edgesTuran (Fintype.card V) k := by
    nlinarith only [hP,h,hN]
  exact (Nat.le_of_mul_le_mul_left hE (show 0<k by omega)).trans (Nat.le_add_right _ 1)

theorem book_lower_large_clique (hk : 2≤k) (hp : 0<p) (hn : 2*k+1≤n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), BookFree G k p ∧
      ¬G.Colorable k ∧ G.edgeFinset.card+n/k=edgesTuran n k+1 := by
  obtain ⟨G,inst,hf,hc,he⟩ := brouwer_lower hk hn
  exact ⟨G,inst,bookfree_of_cliquefree hp hf,hc,he⟩

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p n : ℕ}

theorem turan_two_prod (n : ℕ) : edgesTuran n 2=(n/2)*(n-n/2) := by
  induction n with
  | zero => simp [edgesTuran]
  | succ n ih =>
    rw [turan_increment (by decide : 0<(2:ℕ)),ih]
    have hN := Nat.div_add_mod n 2
    have hm := Nat.mod_lt n (by decide : 0<(2:ℕ))
    rcases show n%2=0 ∨ n%2=1 by omega with h|h
    · have he : (n+1)/2=n/2 := by omega
      rw [he,show n+1-n/2=n-n/2+1 by omega]
      rw [mul_add,mul_one,show n-n/2=n/2 by omega]
    have he : (n+1)/2=n/2+1 := by omega
    rw [he,show n+1-(n/2+1)=n-n/2 by omega,add_mul,one_mul]

theorem turan_two_floor (n : ℕ) : edgesTuran n 2=n^2/4 := by
  rw [turan_two_prod]
  have hN := Nat.div_add_mod n 2
  have hm := Nat.mod_lt n (by decide : 0<(2:ℕ))
  have h : n^2 = 4*((n/2)*(n-n/2))+(n%2) := by
    rcases show n%2=0 ∨ n%2=1 by omega with h|h
    · rw [h,add_zero,show n-n/2=n/2 by omega]
      have hh : n=2*(n/2) := by omega
      nth_rw 1 [hh]
      ring
    rw [h,show n-n/2=n/2+1 by omega]
    have hh : n=2*(n/2)+1 := by omega
    nth_rw 1 [hh]
    ring
  rw [h,add_comm,Nat.add_mul_div_left _ _ (by decide : 0<(4:ℕ)),Nat.div_eq_of_lt (show n%2<4 by omega),zero_add]

theorem turan_two_drop (hn : 3≤n) : edgesTuran (n-1) 2=edgesTuran (n-3) 2+(n-2) := by
  have ha := turan_increment (n:=n-3) (by decide : 0<(2:ℕ))
  have hb := turan_increment (n:=n-2) (by decide : 0<(2:ℕ))
  rw [show n-3+1=n-2 by omega] at ha
  rw [show n-2+1=n-1 by omega] at hb
  omega

def bookTwoStart (p : ℕ) := bookExactStart 2 p+2000*(p+1)+10

theorem triangle_bipartite_rest (hp : 2≤p) (h : BookFree G 2 p) {S : Finset V}
    (hS : G.IsNClique 3 S) (hn : bookTwoStart p ≤ Fintype.card V)
    (hTop : edgesTuran (Fintype.card V-1) 2+2*(p-1) ≤ G.edgeFinset.card) :
    (G.induce ((univ \ S : Finset V) : Set V)).Colorable 2 := by
  classical
  let n := Fintype.card V
  let U := (univ : Finset V) \ S
  let T := G.induce (U : Set V)
  have hU : Fintype.card ↥(U : Set V)=n-3 := by
    rw [finsetCardOnSet,card_sdiff_of_subset (subset_univ _),card_univ,hS.2]
  have hT := bookfree_induce h U
  have h₁ := clique_book_bound h hS
  norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.one_mul,Nat.reduceMul,show (3:ℕ).choose 2=3 by decide] at h₁
  change G.edgeFinset.card ≤ T.edgeFinset.card+(n-3)+(3+6*(p-2)) at h₁
  have hn₀ : 6 ≤ n := by unfold bookTwoStart at hn; omega
  have htri : T.CliqueFree 3 := by
    by_contra hF
    obtain ⟨R,hR⟩ := not_forall.mp hF
    push Not at hR
    let U' := univ \ R
    let T' := T.induce (U' : Set ↥(U : Set V))
    have hU' : Fintype.card ↥(U' : Set ↥(U : Set V))=n-6 := by
      rw [finsetCardOnSet,card_sdiff_of_subset (subset_univ _),card_univ,hU,hR.2]
      omega
    have h₂ := clique_book_bound hT hR
    norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.one_mul,Nat.reduceMul,show (3:ℕ).choose 2=3 by decide] at h₂
    change T.edgeFinset.card ≤ T'.edgeFinset.card+(Fintype.card ↥(U : Set V)-3)+(3+6*(p-2)) at h₂
    rw [hU,show n-3-3=n-6 by omega] at h₂
    have hE : T'.edgeFinset.card ≤ edgesTuran (n-6) 2 := by
      have h₀ : bookExactStart 2 p ≤ Fintype.card ↥(U' : Set ↥(U : Set V)) := by
        rw [hU']
        unfold bookTwoStart at hn
        change bookExactStart 2 p+2000*(p+1)+10 ≤ n at hn
        omega
      simpa only [hU'] using book_ordinary (by decide : (2:ℕ)≤2) (bookfree_induce hT U') h₀
    have h₃ := grouped_increment (by decide : 0<(2:ℕ)) (n-6) 5
    norm_num only [Nat.reduceSub,Nat.mul_one] at h₃
    rw [show n-6+5=n-1 by omega] at h₃
    change edgesTuran (n-1) 2+2*(p-1) ≤ G.edgeFinset.card at hTop
    change bookExactStart 2 p+2000*(p+1)+10 ≤ n at hn
    omega
  by_contra hNC
  have h₂ := brouwer_upper (G:=T) (by decide : (2:ℕ)≤2) (by rw [hU]; unfold bookTwoStart at hn; omega) htri hNC
  rw [hU] at h₂
  have h₃ := turan_two_drop (n:=n) (by omega)
  change edgesTuran (n-1) 2+2*(p-1) ≤ G.edgeFinset.card at hTop
  change bookExactStart 2 p+2000*(p+1)+10 ≤ n at hn
  omega

theorem side_counts (c : V → Fin 2) :
    (allSlots c 0).card+(allSlots c 1).card=Fintype.card V := by
  have h := allSlots_total c
  exact Fin.sum_univ_two (fun i => (allSlots c i).card) ▸ h

theorem binary_capacity (c : V → Fin 2) :
    (completeColors c).edgeFinset.card=(allSlots c 0).card*(allSlots c 1).card := by
  classical
  let A := allSlots c 0
  let B := allSlots c 1
  have hm : univ \ A=B := by
    ext x
    simp only [A,B,mem_sdiff,allSlots,mem_filter,mem_univ,true_and]
    exact (show ∀ i : Fin 2, i ≠ 0 ↔ i=1 by decide) (c x)
  have h := edge_split_set (completeColors c) A
  dsimp only at h
  have hCross (x : V) (hx : x ∈ univ \ A) : localNeighbors (completeColors c) A x=A := by
    ext y
    have hxB : x ∈ B := hm ▸ hx
    have hx₁ : c x=1 := (mem_filter.mp hxB).2
    refine ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,?_⟩⟩
    have hy : c y=0 := (mem_filter.mp h).2
    rw [completeColors_adj,hx₁,hy]
    decide
  have hA : (completeColors c).induce (A : Set V)=⊥ := by
    ext x y
    change (completeColors c).Adj x y ↔ False
    rw [completeColors_adj,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2]
    simp
  have hB : (completeColors c).induce ((univ \ A : Finset V) : Set V)=⊥ := by
    ext x y
    change (completeColors c).Adj x y ↔ False
    have hx : (x : V) ∈ B := hm ▸ (show (x : V) ∈ univ \ A from x.property)
    have hy : (y : V) ∈ B := hm ▸ (show (y : V) ∈ univ \ A from y.property)
    rw [completeColors_adj,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
    simp
  rw [edgeCard_congr hA,edgeCard_congr hB] at h
  have hp : ∑ x ∈ univ \ A,(localNeighbors (completeColors c) A x).card=(univ \ A).card*A.card := by
    calc
      _ = ∑ _ ∈ univ \ A, A.card := sum_congr rfl (fun x hx => congrArg card (hCross x hx))
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [hp,hm] at h
  simpa [A,B,mul_comm] using h

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : ℕ} {S : Finset V}

def usedVertices (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (univ \ S).filter (fun x => (localNeighbors G S x).Nonempty)

theorem pair_contacts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ x ∈ univ \ S, (localNeighbors G S x).card.choose 2 =
      ∑ Q ∈ S.powersetCard 2, (jointNeighbors G Q \ S).card := by
  classical
  calc
    _ = ∑ x ∈ univ \ S, ∑ Q ∈ S.powersetCard 2, if x ∈ jointNeighbors G Q then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← card_powersetCard,← card_filter]
      congr 1
      ext E
      simp only [mem_powersetCard,mem_filter,mem_univ,true_and,localNeighbors,jointNeighbors]
      constructor
      · intro ⟨h,hc⟩
        exact ⟨⟨h.trans (filter_subset _ _),hc⟩,fun y hy => (mem_filter.mp (h hy)).2⟩
      rintro ⟨⟨he,hc⟩,hn⟩
      exact ⟨fun y hy => mem_filter.mpr ⟨he hy,hn y hy⟩,hc⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro Q _
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_filter,mem_sdiff,mem_univ,true_and]
      tauto

theorem triangle_contacts (hS : S.card=3) :
    ∑ x ∈ univ \ S, (localNeighbors G S x).card ≤
      (usedVertices G S).card + ∑ Q ∈ S.powersetCard 2, (jointNeighbors G Q \ S).card := by
  have h (x : V) (hx : x ∈ (univ : Finset V) \ S) :
      (localNeighbors G S x).card ≤ (if x ∈ usedVertices G S then 1 else 0) + (localNeighbors G S x).card.choose 2 := by
    let d := (localNeighbors G S x).card
    have hd : d ≤ 3 := (card_le_card (filter_subset _ _)).trans_eq hS
    have hu : x ∈ usedVertices G S ↔ 0<d :=
      ⟨fun h => card_pos.mpr (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hx,card_pos.mp h⟩⟩
    change d ≤ (if x ∈ usedVertices G S then 1 else 0)+d.choose 2
    simp only [hu]
    rcases show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega with hd|hd|hd|hd <;> rw [hd] <;> decide
  have hh := sum_le_sum h
  rw [sum_add_distrib,pair_contacts,← card_filter] at hh
  have he : (univ \ S).filter (· ∈ usedVertices G S)=usedVertices G S := by
    ext x
    simp [usedVertices]
  rwa [he] at hh

theorem clique_cap (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ S.card.choose 2 := by
  have h := card_le_card (edgeFinset_mono (show G.induce (S : Set V) ≤ ⊤ from le_top))
  have hSC : Fintype.card ↥(S : Set V)=S.card := by rw [← Set.toFinset_card]; simp
  rwa [card_edgeFinset_top_eq_card_choose_two,hSC] at h

theorem triangle_pair_outside (h : BookFree G 2 p) (hS : G.IsNClique 3 S) {Q : Finset V}
    (hQ : Q ∈ S.powersetCard 2) : (jointNeighbors G Q \ S).card ≤ p-2 := by
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hQ
  have h₀ : (S \ Q).card=1 := by rw [card_sdiff_of_subset hsub,hS.2,hcard]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S \ Q).card by omega)
  obtain ⟨hzS,hzQ⟩ := mem_sdiff.mp hz
  have hZ : z ∈ jointNeighbors G Q := mem_filter.mpr ⟨mem_univ _,fun x hx =>
    hS.1 hzS (hsub hx) (fun he => hzQ (he.symm ▸ hx))⟩
  have hP : G.IsNClique 2 Q :=
    ⟨fun x hx y hy hne => hS.1 (hsub hx) (hsub hy) hne,hcard⟩
  have h₁ := h Q hP
  have h₂ := card_le_card (show jointNeighbors G Q \ S ⊆ (jointNeighbors G Q).erase z from
    fun x hx => mem_erase.mpr ⟨fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hzS),(mem_sdiff.mp hx).1⟩)
  rw [card_erase_of_mem hZ] at h₂
  omega

theorem triangle_used (h : BookFree G 2 p) (hS : G.IsNClique 3 S)
    (he : edgesTuran (Fintype.card V-1) 2+2*(p-1) ≤ G.edgeFinset.card)
    (hT : (G.induce ((univ \ S : Finset V) : Set V)).Colorable 2) :
    ((univ \ S) \ usedVertices G S).card ≤ 6*p+2 := by
  classical
  let U := (univ : Finset V) \ S
  let T := G.induce (U : Set V)
  have hcapS := clique_cap G S
  rw [hS.2,show (3:ℕ).choose 2=3 by decide] at hcapS
  have h₁ := edge_split_set G S
  have h₂ := triangle_contacts (G:=G) hS.2
  have h₃ := sum_le_sum (fun Q hQ => triangle_pair_outside h hS hQ)
  rw [sum_const,smul_eq_mul,card_powersetCard,hS.2,show (3:ℕ).choose 2=3 by decide] at h₃
  obtain ⟨c⟩ := hT
  have hsub : T ≤ completeColors c := fun _ _ h => (completeColors_adj c).mpr (c.valid h)
  have h₄ := (card_le_card (edgeFinset_mono hsub)).trans
    ((turan_unique (by decide : 0<(2:ℕ)) (completeColors_free (⇑c))).1)
  have hU : Fintype.card ↥(U : Set V)=Fintype.card V-3 := by
    rw [finsetCardOnSet,card_sdiff_of_subset (subset_univ _),card_univ,hS.2]
  rw [hU] at h₄
  have hN : 3≤Fintype.card V := hS.2 ▸ card_le_univ S
  have hInc := turan_two_drop hN
  have hSum := card_sdiff_add_card_eq_card (filter_subset _ _ : usedVertices G S ⊆ U)
  have hUV : U.card=Fintype.card V-3 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,hS.2]
  change (U \ usedVertices G S).card+(usedVertices G S).card=U.card at hSum
  rw [hUV] at hSum
  change ∑ x ∈ U,(localNeighbors G S x).card ≤ _ at h₂
  change (U \ usedVertices G S).card ≤ 6*p+2
  change G.edgeFinset.card=T.edgeFinset.card+(G.induce (S : Set V)).edgeFinset.card+
    ∑ x ∈ U,(localNeighbors G S x).card at h₁
  omega

theorem triangle_finish (h : BookFree G 2 p) (hS : G.IsNClique 3 S)
    (hMax : (G.induce ((univ \ S : Finset V) : Set V)).edgeFinset.card ≤ edgesTuran (Fintype.card V-3) 2)
    {Q : Finset V} (hQ : Q ∈ S.powersetCard 2) (hEmpty : jointNeighbors G Q \ S=∅) :
    G.edgeFinset.card ≤ edgesTuran (Fintype.card V-1) 2+2*(p-1) := by
  classical
  have hp : 2≤p := by
    have hP : G.IsNClique 2 Q :=
      ⟨fun x hx y hy he => hS.1 ((mem_powersetCard.mp hQ).1 hx) ((mem_powersetCard.mp hQ).1 hy) he,
        (mem_powersetCard.mp hQ).2⟩
    have hF := h Q hP
    have hn : ((S \ Q).card) ≤ (jointNeighbors G Q).card := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,fun y hy => hS.1 (mem_sdiff.mp hx).1 ((mem_powersetCard.mp hQ).1 hy)
        (fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hy))⟩
    rw [card_sdiff_of_subset ((mem_powersetCard.mp hQ).1),hS.2,(mem_powersetCard.mp hQ).2] at hn
    omega
  have hcapS := clique_cap G S
  rw [hS.2,show (3:ℕ).choose 2=3 by decide] at hcapS
  have h₁ := edge_split_set G S
  have h₂ := triangle_contacts (G:=G) hS.2
  have h₃ := sum_le_sum (s:=(S.powersetCard 2).erase Q) (fun P hP => triangle_pair_outside h hS (mem_erase.mp hP).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hQ,card_powersetCard,hS.2,show (3:ℕ).choose 2-1=2 by decide] at h₃
  have h₄ := add_sum_erase (s:=S.powersetCard 2) (fun Q => (jointNeighbors G Q \ S).card) hQ
  dsimp only at h₄
  rw [hEmpty,card_empty,zero_add] at h₄
  have h₅ := card_le_card (filter_subset _ _ : usedVertices G S ⊆ univ \ S)
  change (usedVertices G S).card ≤ ((univ : Finset V) \ S).card at h₅
  rw [card_sdiff_of_subset (subset_univ _),card_univ,hS.2] at h₅
  have hN : 3≤Fintype.card V := hS.2 ▸ card_le_univ S
  have hInc := turan_two_drop hN
  dsimp only at h₁
  omega

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : ℕ} {S : Finset V}
def outsideSet (S : Finset V) : Finset V := univ \ S
local notation "U" => outsideSet S
local notation "T" => G.induce (U : Set V)
variable (c : (T).Coloring (Fin 2))

def toColoredSide (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    (c : ↥A → Fin 2) (x : V) (i : Fin 2) : Finset ↥A :=
  (allSlots c i).filter (fun y => G.Adj x y.val)

theorem book_color_gap (h : BookFree G 2 p) (c : (T).Coloring (Fin 2))
    {x : V} {y : ↥U} {i : Fin 2} {D : ℕ}
    (hGap : ((completeColors c).edgeFinset \ (T).edgeFinset).card ≤ D)
    (hy : G.Adj x y.val) (hiy : c y ≠ i) :
    (toColoredSide G (A:=U) (⇑c) x i).card ≤ D+(p-1) := by
  classical
  let A := toColoredSide G (A:=U) (⇑c) x i
  let B := A.filter (fun z => ¬G.Adj y.val z.val)
  let C := A.filter (fun z => G.Adj y.val z.val)
  have hInj : Set.InjOn (fun z : ↥U => s(y,z)) ↑B := by
    intro z hz w hw he
    rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h,h'⟩
    · exact h
    exact h'.trans h
  have hSubB : B.image (fun z => s(y,z)) ⊆ (completeColors c).edgeFinset \ (T).edgeFinset := by
    intro E hE
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hE
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hci : c z=i := (mem_filter.mp (mem_filter.mp hz).1).2
    have hadj : (completeColors c).Adj y z := (completeColors_adj (⇑c)).mpr (hci.symm ▸ hiy)
    exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr hadj,fun hE => hz' (mem_edgeFinset.mp hE)⟩
  have hB := (card_le_card hSubB).trans hGap
  rw [card_image_of_injOn hInj] at hB
  have hC : C.card ≤ p-1 := by
    let Q : Finset V := {x,y.val}
    have hP : G.IsNClique 2 Q := by
      refine ⟨?_,card_pair hy.ne⟩
      intro u hu w hw he
      change u ∈ Q at hu
      change w ∈ Q at hw
      rcases mem_insert.mp hu with hu|hu <;> rcases mem_insert.mp hw with hw|hw
      · subst u
        subst w
        exact (he rfl).elim
      · subst u
        rw [mem_singleton.mp hw]
        exact hy
      · subst w
        rw [mem_singleton.mp hu]
        exact hy.symm
      exact (he ((mem_singleton.mp hu).trans (mem_singleton.mp hw).symm)).elim
    have hc := h Q hP
    have hsub : C.map (Function.Embedding.subtype _) ⊆ jointNeighbors G Q := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact ((mem_filter.mp (mem_filter.mp hu).1).2).symm
      rw [mem_singleton.mp ht]
      exact ((mem_filter.mp hu).2).symm
    have hhh := card_le_card hsub
    rw [card_map] at hhh
    omega
  have hEq : B ∪ C=A := by ext z; simp [B,C]; tauto
  have hA := card_union_le B C
  rw [hEq] at hA
  change A.card ≤ D+(p-1)
  omega

theorem book_side_coverage (c : (T).Coloring (Fin 2)) (i : Fin 2) :
    (allSlots (V:=↥U) (⇑c) i).card ≤ ((univ \ S) \ usedVertices G S).card +
      ∑ x ∈ S,(toColoredSide G (A:=U) (⇑c) x i).card := by
  classical
  let E := (allSlots c i).filter (fun z => z.val ∉ usedVertices G S)
  have hE : E.card ≤ ((univ \ S) \ usedVertices G S).card := by
    have hSub : E.map (Function.Embedding.subtype _) ⊆ U \ usedVertices G S := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨z.property,(mem_filter.mp hz).2⟩
    have he := card_le_card hSub
    rwa [card_map] at he
  have hSub : allSlots c i ⊆ E ∪ S.biUnion (fun x => toColoredSide G (A:=U) (⇑c) x i) := by
    intro y hy
    by_cases h : y.val ∈ usedVertices G S
    · obtain ⟨x,hx⟩ := (mem_filter.mp h).2
      obtain ⟨hx',hx''⟩ := mem_filter.mp hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx',mem_filter.mpr ⟨hy,hx''.symm⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
  exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add hE card_biUnion_le))

theorem dense_side_vertices (hS : G.IsNClique 3 S) (h : BookFree G 2 p) (hp : 2≤p)
    (hn : bookTwoStart p ≤ Fintype.card V)
    (he : edgesTuran (Fintype.card V-1) 2+2*(p-1) ≤ G.edgeFinset.card)
    (c : (T).Coloring (Fin 2)) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ jointNeighbors G {x,y} \ S=∅ := by
  classical
  let n := Fintype.card V
  let N := Fintype.card ↥(U : Set V)
  let F := completeColors c
  let D := 6*p+2
  let C := D+3*(p+D)
  have hN : N=n-3 := by unfold N n; rw [finsetCardOnSet,outsideSet,card_sdiff_of_subset (subset_univ _),card_univ,hS.2]
  have hn' : bookExactStart 2 p+2000*(p+1)+10≤n := hn
  have hN' : 10<N := by omega
  have hSub : (T) ≤ F := fun _ _ h => (completeColors_adj (⇑c)).mpr (c.valid h)
  have hOrd := (turan_unique (by decide : 0<(2:ℕ)) (completeColors_free (⇑c))).1
  change F.edgeFinset.card ≤ edgesTuran N 2 at hOrd
  have hT := clique_book_bound h hS
  norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.one_mul,Nat.reduceMul,show (3:ℕ).choose 2=3 by decide] at hT
  have hInc := turan_two_drop (show 3≤n by omega)
  change edgesTuran (n-1) 2+2*(p-1) ≤ G.edgeFinset.card at he
  change G.edgeFinset.card ≤ (T).edgeFinset.card+(n-3)+(3+6*(p-2)) at hT
  have hLow : edgesTuran N 2 ≤ (T).edgeFinset.card+D := by rw [hN]; unfold D; omega
  have hGap : (F.edgeFinset \ (T).edgeFinset).card ≤ D := by
    rw [card_sdiff_of_subset (edgeFinset_mono hSub)]
    omega
  have hUse : (U \ usedVertices G S).card ≤ D := triangle_used h hS he ⟨c⟩
  have hSide (i : Fin 2) : C < (allSlots c i).card := by
    have hSum := side_counts (⇑c)
    change (allSlots c 0).card+(allSlots c 1).card=N at hSum
    have hCard := binary_capacity (⇑c)
    change F.edgeFinset.card=_ at hCard
    have h₀ := card_le_card (edgeFinset_mono hSub)
    have h₁ : F.edgeFinset.card ≤ (allSlots c i).card*N := by
      rw [hCard]
      fin_cases i
      · exact Nat.mul_le_mul_left _ (by omega)
      rw [mul_comm ((allSlots c 0).card)]
      exact Nat.mul_le_mul_left _ (by omega)
    by_contra! hSmall
    have h₂ := Nat.mul_le_mul_right N hSmall
    have h₃ := Nat.div_add_mod (N^2) 4
    have h₄ := Nat.mod_lt (N^2) (by decide : 0<(4:ℕ))
    rw [← turan_two_floor] at h₃
    have hC : 8*C ≤ N := by unfold C D; omega
    have hD : D ≤ N := by unfold D; omega
    have h₅ := Nat.mul_le_mul_right N hC
    have h₆ := Nat.mul_le_mul_right N (show 10≤N by omega)
    nlinarith only [h₀,h₁,h₂,h₃,h₄,hD,h₅,h₆,hLow,hN']
  have hRich (i : Fin 2) : ∃ x ∈ S, p+D ≤ (toColoredSide G (A:=U) (⇑c) x i).card := by
    by_contra! hh
    have h₁ := book_side_coverage c i
    change (allSlots (⇑c) i).card ≤ (U \ usedVertices G S).card +
      ∑ x ∈ S,(toColoredSide G (A:=U) (⇑c) x i).card at h₁
    have h₂ := sum_le_sum (fun x hx => (hh x hx).le)
    rw [sum_const,smul_eq_mul,hS.2] at h₂
    have h₃ := hSide i
    unfold C at h₃
    omega
  obtain ⟨x,hx,hX⟩ := hRich 0
  obtain ⟨y,hy,hY⟩ := hRich 1
  have hNo {x : V} {i : Fin 2} (hX : p+D ≤ (toColoredSide G (A:=U) (⇑c) x i).card)
      (z : ↥U) (hz : c z≠i) : ¬G.Adj x z.val := by
    intro hAdj
    have hB := book_color_gap h c hGap hAdj hz
    omega
  have hxy : x≠y := by
    rintro rfl
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (toColoredSide G (A:=U) (⇑c) x 1).card by omega)
    have hcol : c z=1 := (mem_filter.mp (mem_filter.mp hz).1).2
    exact hNo hX z (by rw [hcol]; decide) (mem_filter.mp hz).2
  refine ⟨x,hx,y,hy,hxy,eq_empty_of_forall_notMem ?_⟩
  intro z hz
  obtain ⟨hQ,hzs⟩ := mem_sdiff.mp hz
  let z' : ↥U := ⟨z,mem_sdiff.mpr ⟨mem_univ _,hzs⟩⟩
  have hX' : G.Adj x z := ((mem_filter.mp hQ).2 x (by simp)).symm
  have hY' : G.Adj y z := ((mem_filter.mp hQ).2 y (by simp)).symm
  by_cases hZ : c z'=0
  · exact hNo hY z' (by rw [hZ]; decide) hY'
  exact hNo hX z' hZ hX'

theorem book_upper_two (h : BookFree G 2 p) (hp : 2≤p)
    (hn : bookTwoStart p ≤ Fintype.card V) (hc : ¬G.Colorable 2) :
    G.edgeFinset.card ≤ edgesTuran (Fintype.card V-1) 2+2*(p-1) := by
  by_cases hf : G.CliqueFree 3
  · have hB := brouwer_upper (G:=G) (by decide : (2:ℕ)≤2) (by unfold bookTwoStart at hn; omega) hf hc
    have hN : edgesTuran (Fintype.card V) 2=edgesTuran (Fintype.card V-1) 2+Fintype.card V/2 := by
      have he := turan_increment (n:=Fintype.card V-1) (by decide : 0<(2:ℕ))
      have hP : 1≤Fintype.card V := by unfold bookTwoStart at hn; omega
      rw [Nat.sub_add_cancel hP] at he
      exact he.trans (by congr 1; omega)
    rw [hN] at hB
    omega
  by_contra! he
  obtain ⟨S,hS⟩ := not_forall.mp hf
  push Not at hS
  obtain ⟨c⟩ := triangle_bipartite_rest hp h hS hn he.le
  obtain ⟨x,hx,y,hy,hxy,hEmpty⟩ := dense_side_vertices hS h hp hn he.le c
  let U' := (univ : Finset V) \ S
  have hT : G.induce (U' : Set V) ≤ completeColors c := fun _ _ h => (completeColors_adj (⇑c)).mpr (c.valid h)
  have hCap := (card_le_card (edgeFinset_mono hT)).trans
    (turan_unique (by decide : 0<(2:ℕ)) (completeColors_free (⇑c))).1
  have hU : Fintype.card ↥(U' : Set V)=Fintype.card V-3 := by
    rw [finsetCardOnSet,card_sdiff_of_subset (subset_univ _),card_univ,hS.2]
  rw [hU] at hCap
  exact he.not_ge (triangle_finish h hS hCap (mem_powersetCard.mpr
    ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair hxy⟩) hEmpty)

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {p n : ℕ}

def addHub (G : SimpleGraph V) (D : Finset V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | some x,some y => G.Adj x y
    | some x,none => x ∈ D
    | none,some y => y ∈ D
    | none,none => False
  symm := by rintro (_|x) (_|y) h <;> first | exact h | exact h.symm
  loopless := by rintro (_|x); exact id; exact G.loopless x
instance (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : DecidableRel (addHub G D).Adj :=
  fun x y => by cases x <;> cases y <;> first
    | exact inferInstanceAs (Decidable False)
    | exact inferInstanceAs (Decidable (_ ∈ D))
    | exact inferInstanceAs (Decidable (G.Adj _ _))

def someEmbed : V ↪ Option V := ⟨Option.some,fun _ _ h => Option.some.inj h⟩

theorem addHub_size (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    (addHub G D).edgeFinset.card=G.edgeFinset.card+D.card := by
  classical
  let e (x : V) : ({none}ᶜ : Set (Option V)) := ⟨some x,by simp⟩
  have he : Function.Bijective e := ⟨fun x y h => Option.some.inj (congrArg Subtype.val h),by
    rintro ⟨_ | x,hx⟩
    · exact (hx (by simp)).elim
    exact ⟨x,rfl⟩⟩
  let hIso : G ≃g (addHub G D).induce ({none}ᶜ : Set (Option V)) :=
    ⟨Equiv.ofBijective e he,by intros; rfl⟩
  have hD : (addHub G D).neighborFinset none=D.map someEmbed := by
    ext x
    cases x <;> simp [mem_neighborFinset,addHub,someEmbed]
  have h := split_at (addHub G D) none
  rwa [← hIso.card_edgeFinset_eq,SimpleGraph.degree,hD,card_map,eq_comm] at h

theorem triangle_noncolor {W : Type} {G : SimpleGraph W} {x y z : W}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : ¬G.Colorable 2 := by
  rintro ⟨c⟩
  have h : ∀ a b c : Fin 2, a≠b → a≠c → b≠c → False := by decide
  exact h _ _ _ (c.valid hxy) (c.valid hxz) (c.valid hyz)

theorem addHub_bookFree (c : V → Fin 2) (A B : Finset V)
    (ha : A ⊆ allSlots c 0) (hb : B ⊆ allSlots c 1)
    (hA : A.card=p-1) (hB : B.card=p-1) (hp : 2≤p) :
    BookFree (addHub (completeColors c) (A ∪ B)) 2 p := by
  intro S hS
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hS.2
  have hEdge := hS.1 (show x ∈ ({x,y} : Finset (Option V)) by simp) (show y ∈ ({x,y} : Finset (Option V)) by simp) hxy
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some y =>
      have hN (z : Option V) (hz : z ∈ jointNeighbors (addHub (completeColors c) (A ∪ B)) {none,some y}) :
          ∃ w : V, z=some w ∧ w ∈ A ∪ B ∧ c w ≠ c y := by
        have h₁ := (mem_filter.mp hz).2 none (by simp)
        have h₂ := (mem_filter.mp hz).2 (some y) (by simp)
        cases z with
        | none => exact ((addHub _ _).loopless _ h₁).elim
        | some w => exact ⟨w,rfl,h₁,(completeColors_adj c).mp h₂⟩
      have hlimit (D : Finset V) (hD : D.card=p-1)
          (hPick : ∀ w ∈ A ∪ B, c w≠c y → w ∈ D) :
          (jointNeighbors (addHub (completeColors c) (A ∪ B)) {none,some y}).card < p := by
        have hh := card_le_card (show jointNeighbors (addHub (completeColors c) (A ∪ B)) {none,some y} ⊆
          D.map someEmbed from fun z hz => by
          obtain ⟨w,rfl,hw,he⟩ := hN z hz
          exact mem_map.mpr ⟨w,hPick w hw he,rfl⟩)
        rw [card_map,hD] at hh
        omega
      by_cases h : c y=0
      · apply hlimit B hB
        intro w hw hne
        exact (mem_union.mp hw).resolve_left (fun ha' => hne (((mem_filter.mp (ha ha')).2).trans h.symm))
      have h' : c y=1 := (show ∀ x : Fin 2, x≠0 → x=1 by decide) _ h
      apply hlimit A hA
      intro w hw hne
      exact (mem_union.mp hw).resolve_right (fun hb' => hne (((mem_filter.mp (hb hb')).2).trans h'.symm))
  | some x =>
    cases y with
    | none =>
      rw [pair_comm]
      have hN (z : Option V) (hz : z ∈ jointNeighbors (addHub (completeColors c) (A ∪ B)) {none,some x}) :
          ∃ w : V, z=some w ∧ w ∈ A ∪ B ∧ c w ≠ c x := by
        have h₁ := (mem_filter.mp hz).2 none (by simp)
        have h₂ := (mem_filter.mp hz).2 (some x) (by simp)
        cases z with
        | none => exact ((addHub _ _).loopless _ h₁).elim
        | some w => exact ⟨w,rfl,h₁,(completeColors_adj c).mp h₂⟩
      have hlimit (D : Finset V) (hD : D.card=p-1)
          (hPick : ∀ w ∈ A ∪ B, c w≠c x → w ∈ D) :
          (jointNeighbors (addHub (completeColors c) (A ∪ B)) {none,some x}).card < p := by
        have hh := card_le_card (show jointNeighbors (addHub (completeColors c) (A ∪ B)) {none,some x} ⊆
          D.map someEmbed from fun z hz => by
          obtain ⟨w,rfl,hw,he⟩ := hN z hz
          exact mem_map.mpr ⟨w,hPick w hw he,rfl⟩)
        rw [card_map,hD] at hh
        omega
      by_cases h : c x=0
      · apply hlimit B hB
        intro w hw hne
        exact (mem_union.mp hw).resolve_left (fun ha' => hne (((mem_filter.mp (ha ha')).2).trans h.symm))
      have h' : c x=1 := (show ∀ x : Fin 2, x≠0 → x=1 by decide) _ h
      apply hlimit A hA
      intro w hw hne
      exact (mem_union.mp hw).resolve_right (fun hb' => hne (((mem_filter.mp (hb hb')).2).trans h'.symm))
    | some y =>
      have hcxy : c x≠c y := (completeColors_adj c).mp hEdge
      have hsub : jointNeighbors (addHub (completeColors c) (A ∪ B)) {some x,some y} ⊆ {none} := by
        intro z hz
        cases z with
        | none => simp
        | some z =>
          have h₁ := (mem_filter.mp hz).2 (some x) (by simp)
          have h₂ := (mem_filter.mp hz).2 (some y) (by simp)
          exact ((show ∀ a b c : Fin 2, a≠b → a≠c → b≠c → False by decide)
            _ _ _ ((completeColors_adj c).mp h₁) ((completeColors_adj c).mp h₂) hcxy).elim
      have hl := card_le_card hsub
      rw [card_singleton] at hl
      omega

theorem residue_at_least {r j : ℕ} (hj : j<2) :
    r/2 ≤ ((univ : Finset (Fin r)).filter (fun x => x.val%2=j)).card := by
  let f (i : Fin (r/2)) : Fin r := ⟨j+2*i.val,by have := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro i l he
    apply Fin.ext
    have hh : j+2*i.val=j+2*l.val := congrArg Fin.val he
    omega
  have hI : (univ : Finset (Fin (r/2))).image f ⊆ univ.filter (fun x : Fin r => x.val%2=j) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (j+2*i.val)%2=j
    omega
  have h := card_le_card hI
  rwa [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at h

theorem book_lower_two (hp : 2≤p) (hn : 2*(p-1)+1≤n) :
    ∃ (G : SimpleGraph (Option (Fin (n-1)))) (_ : DecidableRel G.Adj), BookFree G 2 p ∧
      ¬G.Colorable 2 ∧ G.edgeFinset.card=(n-1)^2/4+2*(p-1) := by
  classical
  let c (x : Fin (n-1)) : Fin 2 := ⟨x.val%2,Nat.mod_lt _ (by decide)⟩
  have hCap (i : Fin 2) : p-1 ≤ (allSlots c i).card := by
    have h : (allSlots c i)=(univ : Finset (Fin (n-1))).filter (fun x => x.val%2=i.val) := by
      ext x
      simp [allSlots,c,Fin.ext_iff]
    rw [h]
    exact (show p-1≤(n-1)/2 by omega).trans (residue_at_least i.isLt)
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq (hCap 0)
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq (hCap 1)
  let G := addHub (completeColors c) (A ∪ B)
  have hf := addHub_bookFree c A B ha hb hA hB hp
  obtain ⟨a,haa⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨b,hbb⟩ := card_pos.mp (show 0<B.card by omega)
  have ha' : c a=0 := (mem_filter.mp (ha haa)).2
  have hb' : c b=1 := (mem_filter.mp (hb hbb)).2
  have hm : G.Adj (some a) (some b) := (completeColors_adj c).mpr (by rw [ha',hb']; decide)
  have hc := triangle_noncolor (G:=G) (x:=none) (y:=some a) (z:=some b) (mem_union_left _ haa) (mem_union_right _ hbb) hm
  have ht : completeColors c=turanGraph (n-1) 2 := by
    ext x y
    rw [completeColors_adj,turanGraph_adj]
    exact ⟨fun h e => h (Fin.ext e),fun h e => h (congrArg Fin.val e)⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (by decide : (0:Fin 2)≠1) (((mem_filter.mp (ha hx)).2).symm.trans (mem_filter.mp (hb hy)).2)
  have h := addHub_size (completeColors c) (A ∪ B)
  rw [edgeCard_congr ht,card_union_of_disjoint hd,hA,hB,← edgesTuran,turan_two_floor] at h
  exact ⟨G,inferInstance,hf,hc,by linarith only [h]⟩

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {k p n : ℕ}

theorem book_large_clique (hk : 3≤k) (hp : 2≤p) (hn : bookExactStart k p ≤ n) :
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      BookFree G k p → ¬G.Colorable k → G.edgeFinset.card ≤ brouwerTarget n k) ∧
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), BookFree G k p ∧
      ¬G.Colorable k ∧ G.edgeFinset.card=brouwerTarget n k := by
  have hn' : 2*k+1 ≤ n := by unfold bookExactStart at hn; omega
  refine ⟨?_,?_⟩
  · intro G _ hG hc
    have h := book_upper_large_clique hk hG (by rwa [Fintype.card_fin]) hc
    rw [Fintype.card_fin] at h
    unfold brouwerTarget
    omega
  obtain ⟨G,inst,hf,hc,he⟩ := (brouwer (by omega : 2≤k) hn').2
  exact ⟨G,inst,bookfree_of_cliquefree (by omega) hf,hc,he⟩

theorem book_two (hp : 2≤p) (hn : bookTwoStart p ≤ n) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=n → BookFree G 2 p → ¬G.Colorable 2 → G.edgeFinset.card ≤ (n-1)^2/4+2*(p-1)) ∧
    ∃ (G : SimpleGraph (Option (Fin (n-1)))) (_ : DecidableRel G.Adj), BookFree G 2 p ∧
      ¬G.Colorable 2 ∧ G.edgeFinset.card=(n-1)^2/4+2*(p-1) := by
  refine ⟨?_,book_lower_two hp (by unfold bookTwoStart at hn; omega)⟩
  intro V _ _ G _ hV hG hc
  have h := book_upper_two hG hp (by rwa [hV]) hc
  rwa [hV,turan_two_floor] at h

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {n q : ℕ}

def HasCycleLen (m : ℕ) [NeZero m] (G : SimpleGraph V) :=
  ∃ f : Fin m ↪ V, ∀ i, G.Adj (f i) (f (i+1))

theorem odd_cannot_alternate (q : ℕ) (hq : 1≤q) (c : Fin (2*q+1) → Fin 2) :
    ¬ ∀ i, c i ≠ c (i+1) := by
  intro h
  have hval1 : (1 : Fin (2*q+1)).val=1 := by
    change 1%(2*q+1)=1
    exact Nat.mod_eq_of_lt (by omega)
  have hh (j : ℕ) (hj : j<2*q+1) : c ⟨j,hj⟩=c 0 ↔ j%2=0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht : (⟨j,by omega⟩ : Fin (2*q+1)) + 1 = ⟨j+1,hj⟩ := by
        apply Fin.ext
        rw [Fin.val_add,hval1]
        exact Nat.mod_eq_of_lt hj
      have he := h ⟨j,by omega⟩
      rw [ht] at he
      have hAlt : ∀ a b c : Fin 2, a≠b → (b=c ↔ a≠c) := by decide
      rw [hAlt _ _ _ he,ne_eq,ih (by omega)]
      omega
  let z := Fin.last (2*q)
  have hLast : z+1=0 := by
    apply Fin.ext
    rw [Fin.val_add,hval1]
    change (2*q+1)%(2*q+1)=0
    exact Nat.mod_self _
  exact h z (hLast.symm ▸ ((hh (2*q) (by omega)).mpr (by omega)))

def triangleAttachment (G : SimpleGraph V) (a : V) : SimpleGraph (Option (Option V)) :=
  addHub (addHub G {a}) {none,some a}
instance (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : DecidableRel (triangleAttachment G a).Adj :=
  inferInstanceAs (DecidableRel (addHub (addHub G {a}) {none,some a}).Adj)

theorem triangleAttachment_size (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (triangleAttachment G a).edgeFinset.card=G.edgeFinset.card+3 := by
  unfold triangleAttachment
  have h₁ : ({none,some a} : Finset (Option V)).card=2 := card_pair (by simp)
  rw [addHub_size,addHub_size,h₁,card_singleton]

theorem triangleAttachment_noncolor (G : SimpleGraph V) (a : V) :
    ¬(triangleAttachment G a).Colorable 2 := by
  apply triangle_noncolor (x:=none) (y:=some none) (z:=some (some a))
  · simp [triangleAttachment,addHub]
  · simp [triangleAttachment,addHub]
  simp [triangleAttachment,addHub]

theorem triangleAttachment_odd_free (G : SimpleGraph V) (a : V) (hG : G.Colorable 2)
    (hq : 2≤q) : ¬ HasCycleLen (2*q+1) (triangleAttachment G a) := by
  rintro ⟨f,hf⟩
  let L := 2*q+1
  let top : Option (Option V) := none
  let mid : Option (Option V) := some none
  let anchor : Option (Option V) := some (some a)
  have htop (z : Option (Option V)) (hz : (triangleAttachment G a).Adj top z) : z=mid ∨ z=anchor := by
    cases z with
    | none => exact ((triangleAttachment G a).loopless top hz).elim
    | some y => simpa [triangleAttachment,addHub,top,mid,anchor] using hz
  have hmid (z : Option (Option V)) (hz : (triangleAttachment G a).Adj mid z) : z=top ∨ z=anchor := by
    rcases z with _|(_|z)
    · exact Or.inl rfl
    · exact ((triangleAttachment G a).loopless mid hz).elim
    have hz' : z=a := by simpa [triangleAttachment,addHub,mid] using hz
    exact Or.inr (congrArg (fun u => some (some u)) hz')
  have hval1 : (1 : Fin L).val=1 := Nat.mod_eq_of_lt (show 1<L by unfold L; omega)
  have hval2 : (2 : Fin L).val=2 := Nat.mod_eq_of_lt (show 2<L by unfold L; omega)
  have h12 : (1 : Fin L)+1=2 := by
    apply Fin.ext
    rw [Fin.val_add,hval1,hval2]
    exact Nat.mod_eq_of_lt (show 2<L by unfold L; omega)
  have noTop (i : Fin L) : f i≠top := by
    intro h
    let g (j : Fin L) := f (i+j)
    have hg : Function.Injective g := fun j k h => add_left_cancel (f.injective h)
    have hE (j : Fin L) : (triangleAttachment G a).Adj (g j) (g (j+1)) := by
      unfold g
      rw [← add_assoc]
      exact hf (i+j)
    have h0 : g 0=top := by simpa [g] using h
    let z : Fin L := Fin.last (2*q)
    let w : Fin L := ⟨2*q-1,by unfold L; omega⟩
    have hz : z+1=0 := by
      apply Fin.ext
      rw [Fin.val_add,hval1]
      change (2*q+1)%(2*q+1)=0
      exact Nat.mod_self _
    have hw : w+1=z := by
      apply Fin.ext
      rw [Fin.val_add,hval1]
      change (2*q-1+1)%(2*q+1)=2*q
      rw [show 2*q-1+1=2*q by omega,Nat.mod_eq_of_lt (by omega : 2*q<2*q+1)]
    have hB (u j : Fin L) (hu : g u=g j) : u.val=j.val := congrArg Fin.val (hg hu)
    have hNext : g 1=mid ∨ g 1=anchor := by
      have hh := hE 0
      rw [zero_add,h0] at hh
      exact htop _ hh
    have hPrev : g z=mid ∨ g z=anchor := by
      have hh := hE z
      rw [hz,h0] at hh
      exact htop _ hh.symm
    rcases hNext with h₁|h₁
    · have hZ : g z=anchor := hPrev.resolve_left (fun he => by
        have h' := hB 1 z (h₁.trans he.symm)
        rw [hval1] at h'
        change 1=2*q at h'
        omega)
      have h₂ : g 2=top ∨ g 2=anchor := by
        have hh := hE 1
        rw [h12,h₁] at hh
        exact hmid _ hh
      have h₂' := h₂.resolve_left (fun he => by
        have h' := hB 2 0 (he.trans h0.symm)
        rw [hval2] at h'
        change 2=0 at h'
        contradiction)
      have h' := hB 2 z (h₂'.trans hZ.symm)
      rw [hval2] at h'
      change 2=2*q at h'
      omega
    have hZ : g z=mid := hPrev.resolve_right (fun he => by
      have h' := hB 1 z (h₁.trans he.symm)
      rw [hval1] at h'
      change 1=2*q at h'
      omega)
    have hW : g w=top ∨ g w=anchor := by
      have hh := hE w
      rw [hw,hZ] at hh
      exact hmid _ hh.symm
    rcases hW with hW|hW
    · have he := hB w 0 (hW.trans h0.symm)
      change 2*q-1=0 at he
      omega
    have he := hB w 1 (hW.trans h₁.symm)
    rw [hval1] at he
    change 2*q-1=1 at he
    omega
  have noMid (i : Fin L) : f i≠mid := by
    intro h
    let z := i-1
    have hZ : z+1=i := sub_add_cancel _ _
    have hN := hf i
    rw [h] at hN
    have hP := hf z
    rw [hZ,h] at hP
    have h₀ := (hmid _ hN).resolve_left (noTop _)
    have h₁ := (hmid _ hP.symm).resolve_left (noTop _)
    have he : i+1=z := f.injective (h₀.trans h₁.symm)
    have he' : (2 : Fin L)=0 := by
      apply add_left_cancel (a:=i)
      calc
        i+2 = (i+1)+1 := by rw [add_assoc,h12]
        _ = z+1 := congrArg (·+1) he
        _ = i+0 := hZ.trans (add_zero _).symm
    have hVal := congrArg Fin.val he'
    rw [hval2] at hVal
    change 2=0 at hVal
    contradiction
  have hPick (i : Fin L) : ∃ x : V, f i=some (some x) := by
    rcases h : f i with _|(_|x)
    · exact (noTop i h).elim
    · exact (noMid i h).elim
    exact ⟨x,rfl⟩
  choose vertices hv using hPick
  obtain ⟨c⟩ := hG
  apply odd_cannot_alternate q (by omega) (fun i => c (vertices i))
  intro i
  have he := hf i
  rw [hv i,hv (i+1)] at he
  exact c.valid (show G.Adj _ _ from he)

theorem odd_lower (hq : 2≤q) (hn : 3≤n) :
    ∃ (G : SimpleGraph (Option (Option (Fin (n-2))))) (_ : DecidableRel G.Adj),
      ¬ HasCycleLen (2*q+1) G ∧ ¬G.Colorable 2 ∧ G.edgeFinset.card=(n-2)^2/4+3 := by
  let a : Fin (n-2) := ⟨0,by omega⟩
  let T := turanGraph (n-2) 2
  let G := triangleAttachment T a
  have hG := triangleAttachment_odd_free T a (turan_colorable (by decide : 0<(2:ℕ))) hq
  refine ⟨G,inferInstance,hG,triangleAttachment_noncolor T a,?_⟩
  change (triangleAttachment T a).edgeFinset.card=_
  rw [triangleAttachment_size,show T.edgeFinset.card=edgesTuran (n-2) 2 from rfl,turan_two_floor]

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {F A B : Finset V} {x y z : V} {d m R : ℕ}

def InteriorPath (G : SimpleGraph V) (x y : V) (d : ℕ) (F : Finset V) :=
  ∃ L : List V, L.length+1=d ∧
    (x :: L ++ [y]).IsChain G.Adj ∧ (x :: L ++ [y]).Nodup ∧
    ∀ z ∈ L, z ∉ F

theorem find_outside {A F : Finset V} (h : F.card < A.card) : ∃ x ∈ A, x ∉ F := by
  by_contra! hn
  exact (not_le_of_gt h) (card_le_card hn)

theorem path_prepend (h : InteriorPath G z y d (insert x F)) (hx : G.Adj x z) (hxy : x ≠ y) (hz : z ∉ F) :
    InteriorPath G x y (d+1) F := by
  obtain ⟨L,hL,hC,hN,hF⟩ := h
  refine ⟨z :: L,by simp; omega,?_ ,?_ ,?_⟩
  · exact List.isChain_cons_cons.mpr ⟨hx,hC⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_,hN⟩
    intro hh
    change x ∈ z :: (L ++ [y]) at hh
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hh
    rcases hh with h|h|h
    · exact hx.ne h
    · exact hF _ h (mem_insert_self _ _)
    exact hxy h
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact hz
  exact fun hh => hF _ hw (mem_insert_of_mem hh)

theorem path_reverse (h : InteriorPath G x y d F) : InteriorPath G y x d F := by
  obtain ⟨L,hL,hC,hN,hF⟩ := h
  have he : (x :: L ++ [y]).reverse=y :: L.reverse ++ [x] := by simp
  refine ⟨L.reverse,by simpa,?_ ,?_ ,?_⟩
  · rw [← he]
    rw [List.isChain_reverse]
    exact hC.imp (fun _ _ h => h.symm)
  · rw [← he]
    simpa only [List.nodup_reverse] using hN
  intro z hz
  exact hF z (List.mem_reverse.mp hz)

theorem path_append (h : InteriorPath G x z d (insert y F)) (hz : G.Adj z y) (hxy : x ≠ y) (hF : z ∉ F) :
    InteriorPath G x y (d+1) F :=
  path_reverse (path_prepend (path_reverse h) hz.symm hxy.symm hF)

theorem cycle_from_order {Z : List V} {k : ℕ} [NeZero k] (hk : 2≤k)
    (hZ : Z.length=k) (hN : Z.Nodup) (hC : Z.IsChain G.Adj)
    (hEnd : G.Adj (Z.get ⟨k-1,by omega⟩) (Z.get ⟨0,by omega⟩)) :
    HasCycleLen k G := by
  let f (i : Fin k) : V := Z.get (Fin.cast hZ.symm i)
  have hf : Function.Injective f := (List.nodup_iff_injective_get.mp hN).comp (Fin.cast_injective _)
  refine ⟨⟨f,hf⟩,?_⟩
  intro i
  change G.Adj (f i) (f (i+1))
  have hOne : (1 : Fin k).val=1 := Nat.mod_eq_of_lt (show 1<k by omega)
  cases eq_or_lt_of_le (show i.val ≤ k-1 by have := i.isLt; omega) with
  | inl hi =>
    have h₀ : (i+1 : Fin k)=0 := by
      apply Fin.ext
      rw [Fin.val_add,hOne,hi,show k-1+1=k by omega,Nat.mod_self]
      exact (Fin.val_zero k).symm
    have h₁ : f i=Z.get ⟨k-1,by omega⟩ := by
      have he : Fin.cast hZ.symm i=(⟨k-1,by omega⟩ : Fin Z.length) := Fin.ext hi
      exact congrArg Z.get he
    have h₂ : f 0=Z.get ⟨0,by omega⟩ := rfl
    simpa only [h₀,h₁,h₂] using hEnd
  | inr hi =>
    have hi' : i.val+1 < Z.length := by omega
    have hstep : (i+1 : Fin k).val=i.val+1 := by
      rw [Fin.val_add,hOne,Nat.mod_eq_of_lt (hi'.trans_eq hZ)]
    exact (by simpa only [f,Fin.val_cast,List.get_eq_getElem,hstep] using
      List.isChain_iff_getElem.mp hC i.val hi')

theorem path_close (h : InteriorPath G x y d F) (he : G.Adj y x) :
    HasCycleLen (d+1) G := by
  obtain ⟨L,hL,hC,hN,_⟩ := h
  let Z := x :: L ++ [y]
  have hZ : Z.length=d+1 := by unfold Z; simp; omega
  refine cycle_from_order (show 2≤d+1 by omega) hZ hN hC ?_
  have hn : Z≠[] := by simp [Z]
  have hi : d+1-1=Z.length-1 := by omega
  have hLast : Z.get ⟨d+1-1,by omega⟩=Z.getLast hn := by
    simp only [List.get_eq_getElem,hi,← List.getLast_eq_getElem hn]
  rw [hLast,show Z.getLast hn=y by simp [Z]]
  exact he

theorem path_avoid_mono (h : InteriorPath G x y d B) (hF : F ⊆ B) : InteriorPath G x y d F := by
  obtain ⟨L,hl,hC,hN,hB⟩ := h
  exact ⟨L,hl,hC,hN,fun z hz hf => hB z hz (hF hf)⟩

def StrongSides (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (R : ℕ) :=
  Disjoint A B ∧ R ≤ A.card ∧ R ≤ B.card ∧
    (∀ x ∈ A, ∀ y ∈ A, x≠y → R ≤ (localNeighbors G B x ∩ localNeighbors G B y).card) ∧
    (∀ x ∈ B, ∀ y ∈ B, x≠y → R ≤ (localNeighbors G A x ∩ localNeighbors G A y).card)

theorem StrongSides.swap (h : StrongSides G A B R) : StrongSides G B A R :=
  ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩

theorem strong_even_path (h : StrongSides G A B R)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x≠y) (hm : 1≤m) (hF : F.card+2*m ≤ R) :
    InteriorPath G x y (2*m) F := by
  induction m generalizing x F with
  | zero => omega
  | succ m ih =>
    obtain ⟨w,hw,hw'⟩ := find_outside (show F.card < (localNeighbors G B x ∩ localNeighbors G B y).card from
      (show F.card<R by omega).trans_le (h.2.2.2.1 x hx y hy hne))
    obtain ⟨hwx,hwy⟩ := mem_inter.mp hw
    obtain ⟨hwB,he₁⟩ := mem_filter.mp hwx
    have he₂ := (mem_filter.mp hwy).2
    have hxw : x ≠ w := fun he => disjoint_left.mp h.1 hx (he.symm ▸ hwB)
    have hyw : y ≠ w := fun he => disjoint_left.mp h.1 hy (he.symm ▸ hwB)
    by_cases hm0 : m=0
    · subst m
      refine ⟨[w],rfl,List.isChain_cons_cons.mpr ⟨he₁,List.isChain_cons_cons.mpr ⟨he₂.symm,List.IsChain.singleton _⟩⟩,?_ ,?_⟩
      · simp [hxw,hne,hyw.symm]
      intro u hu
      rw [List.mem_singleton.mp hu]
      exact hw'
    let E := insert x (insert y F)
    have hE : E.card ≤ F.card+2 := by
      have h₀ := card_insert_le x (insert y F)
      have h₁ := card_insert_le y F
      change (insert x (insert y F)).card≤F.card+2
      omega
    obtain ⟨z,hz,hz'⟩ := find_outside (hE.trans_lt ((show F.card+2<R by omega).trans_le h.2.1))
    have hzF : z ∉ F := fun he => hz' (mem_insert_of_mem (mem_insert_of_mem he))
    have hzx : z≠x := fun he => hz' (he.symm ▸ mem_insert_self _ _)
    have hzy : z≠y := fun he => hz' (he.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    obtain ⟨u,hu,huF⟩ := find_outside ((show F.card<R by omega).trans_le (h.2.2.2.1 x hx z hz hzx.symm))
    obtain ⟨huX,huZ⟩ := mem_inter.mp hu
    obtain ⟨huB,huX'⟩ := mem_filter.mp huX
    have huZ' := (mem_filter.mp huZ).2
    have huY : u ≠ y := fun he => disjoint_left.mp h.1 hy (he ▸ huB)
    have huXne : u ≠ x := huX'.ne.symm
    have hCap : (insert u (insert x F)).card+2*m≤R := by
      have := card_insert_le u (insert x F)
      have := card_insert_le x F
      omega
    have hPath := ih hz hzy (by omega) hCap
    have h₁ := path_prepend hPath huZ'.symm huY (fun he => (mem_insert.mp he).elim hzx hzF)
    have h₂ := path_prepend h₁ huX' hne huF
    rw [show 2*(m+1)=2*m+1+1 by ring]
    exact h₂

theorem strong_odd_path (h : StrongSides G A B R)
    (hx : x∈A) (hy : y∈B) (hm : 1≤m) (hF : F.card+2*m+1≤R) :
    InteriorPath G x y (2*m+1) F := by
  obtain ⟨z,hz,hzne⟩ := find_outside (show ({x} : Finset V).card<A.card by
    simp; exact (show 1<R by omega).trans_le h.2.1)
  have hzx : x≠z := fun he => hzne (he ▸ mem_singleton_self _)
  have hδ : R ≤ (localNeighbors G B x).card :=
    (h.2.2.2.1 x hx z hz hzx).trans (card_le_card inter_subset_left)
  obtain ⟨w,hw,hw'⟩ := find_outside ((show (insert y F).card<R by have := card_insert_le y F; omega).trans_le hδ)
  have hwy : w≠y := fun he => hw' (he.symm ▸ mem_insert_self _ _)
  have hwF : w∉F := fun he => hw' (mem_insert_of_mem he)
  have hxyn : x≠y := fun he => disjoint_left.mp h.1 hx (he.symm ▸ hy)
  have hP := strong_even_path h.swap (mem_filter.mp hw).1 hy hwy hm
    (F:=insert x F) (show (insert x F).card+2*m≤R by have := card_insert_le x F; omega)
  exact path_prepend hP (mem_filter.mp hw).2 hxyn hwF

theorem high_degree_chain {S : Finset V} (hS : S.Nonempty)
    (h : ∀ x ∈ S, d ≤ (localNeighbors G S x).card) :
    ∃ L : List V, L.length=d+1 ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S := by
  classical
  have build (j : ℕ) (hj : j≤d) : ∃ L : List V, L.length=j+1 ∧
    L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S := by
    induction j with
    | zero =>
      obtain ⟨x,hx⟩ := hS
      exact ⟨[x],rfl,by simp,by simp,by simpa⟩
    | succ j ih =>
      obtain ⟨L,hl,hN,hC,hs⟩ := ih (by omega)
      cases L with
      | nil => simp at hl
      | cons x L =>
        have hBound : ((x :: L).toFinset.erase x).card < (localNeighbors G S x).card := by
          rw [card_erase_of_mem (by simp),List.toFinset_card_of_nodup hN,hl]
          exact (show j+1-1<d by omega).trans_le (h x (hs x (by simp)))
        obtain ⟨z,hz,hzn⟩ := find_outside hBound
        have hzn' : z ∉ (x :: L) := fun he => hzn (mem_erase.mpr
          ⟨(mem_filter.mp hz).2.ne.symm,List.mem_toFinset.mpr he⟩)
        have hl' : (z :: x :: L).length=j+1+1 := by change (x :: L).length+1=_; rw [hl]
        refine ⟨z :: x :: L,hl',List.nodup_cons.mpr ⟨hzn',hN⟩,
          List.isChain_cons_cons.mpr ⟨(mem_filter.mp hz).2.symm,hC⟩,?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact (mem_filter.mp hz).1
        exact hs w hw
  obtain ⟨L,hL,hN,hC,hS'⟩ := build d le_rfl
  exact ⟨L,hL,hN,hC,hS'⟩

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2700000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ}

def internalEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  G.edgeFinset ∩ S.sym2

theorem internal_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (internalEdges G S).card=(G.induce (S : Set V)).edgeFinset.card := by
  classical
  have h := congrArg card (G.map_edgeFinset_induce (s:=(S : Set V)))
  rw [card_map,edgeCard_natCard] at h
  rw [edgeCard_natCard]
  refine Eq.trans ?_ h.symm
  congr 1
  ext E
  refine E.ind ?_
  intro x y
  simp [internalEdges]

theorem internal_erase (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) (hx : x ∈ S) :
    (internalEdges G (S.erase x)).card+(localNeighbors G S x).card=(internalEdges G S).card := by
  classical
  let L := localNeighbors G S x
  let C := L.image (fun y => s(x,y))
  have hinj : Set.InjOn (fun y => s(x,y)) ↑L := by
    intro y hy z hz he
    rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h₁,h₂⟩
    · exact h
    exact h₂.trans h₁
  have hC (a b : V) : s(a,b) ∈ C ↔ G.Adj a b ∧ a∈S ∧ b∈S ∧ (a=x ∨ b=x) := by
    constructor
    · intro he
      obtain ⟨y,hy,he⟩ := mem_image.mp he
      obtain ⟨hys,hy⟩ := mem_filter.mp hy
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hy,hx,hys,Or.inl rfl⟩
      exact ⟨hy.symm,hys,hx,Or.inr rfl⟩
    rintro ⟨h,ha,hb,rfl|rfl⟩
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,rfl⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h.symm⟩,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
  have hUnion : internalEdges G (S.erase x) ∪ C=internalEdges G S := by
    ext e
    refine e.ind ?_
    intro a b
    simp only [mem_union,hC,internalEdges,mem_inter,mem_edgeFinset,mem_edgeSet,mk_mem_sym2_iff,mem_erase]
    tauto
  have hD : Disjoint (internalEdges G (S.erase x)) C := by
    apply disjoint_left.mpr
    intro e
    refine e.ind ?_
    intro a b
    simp only [hC,internalEdges,mem_inter,mem_edgeFinset,mem_edgeSet,mk_mem_sym2_iff,mem_erase]
    tauto
  have hh := congrArg card hUnion
  rw [card_union_of_disjoint hD,card_image_of_injOn hinj] at hh
  exact hh

theorem neighbor_chain_closes (hNC : ¬HasCycleLen (2*q+1) G) {v : V} {L : List V}
    (hL : L.length=2*q) (hq : 1≤q) (hN : L.Nodup) (hC : L.IsChain G.Adj)
    (hV : ∀ x∈L, G.Adj v x) : False := by
  cases L with
  | nil => simp at hL; omega
  | cons x L =>
    let M := v :: x :: L
    have hM : M.length=2*q+1 := by change (x::L).length+1=_; rw [hL]
    have hMN : M.Nodup := List.nodup_cons.mpr
      ⟨fun he => G.loopless _ (hV _ he),hN⟩
    have hMC : M.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hV x (by simp),hC⟩
    apply hNC
    refine cycle_from_order (show 2≤2*q+1 by omega) hM hMN hMC ?_
    have hn : M≠[] := by simp [M]
    have hn' : x::L≠[] := by simp
    have hIdx : 2*q+1-1=M.length-1 := by omega
    have hLast : M.get ⟨2*q+1-1,by omega⟩=M.getLast hn := by
      simp only [List.get_eq_getElem,hIdx,← List.getLast_eq_getElem hn]
    have hLast' : M.getLast hn=(x::L).getLast hn' := by simp [M]
    rw [hLast,hLast']
    exact (hV _ (List.getLast_mem hn')).symm

theorem local_path_free_cap (hNC : ¬HasCycleLen (2*q+1) G) (hq : 1≤q) (v : V)
    {S : Finset V} (hs : S ⊆ G.neighborFinset v) :
    (internalEdges G S).card ≤ (2*q-2)*S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hEmpty : S=∅
    · subst S
      simp [internalEdges]
    have hS : S.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
    have hδ : ∃ x∈S, (localNeighbors G S x).card ≤ 2*q-2 := by
      by_contra! hn
      obtain ⟨L,hL,hN,hC,hSub⟩ := high_degree_chain (G:=G) hS (d:=2*q-1) (fun x hx => by
        have := hn x hx
        omega)
      exact neighbor_chain_closes hNC (by omega) hq hN hC (fun x hx => (G.mem_neighborFinset v x).mp (hs (hSub x hx)))
    obtain ⟨x,hx,hx'⟩ := hδ
    have h₁ := ih (S.erase x) (erase_ssubset hx) ((erase_subset _ _).trans hs)
    have h₂ := internal_erase G S x hx
    have he := card_erase_add_one hx
    have he' := congrArg ((2*q-2)*·) he
    dsimp only at he'
    rw [mul_add,mul_one] at he'
    omega

def across (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  ∑ x ∈ A,(localNeighbors G B x).card

theorem across_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    across G A B=across G B A := by
  unfold across
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [localNeighbors,card_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [localNeighbors,card_filter]
      apply sum_congr rfl
      intro x _
      by_cases ha : G.Adj x y
      · simp [ha,ha.symm]
      have hb : ¬G.Adj y x := fun h => ha h.symm
      rw [if_neg ha,if_neg hb]

theorem sum_internal_degrees (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    across G S S=2*(internalEdges G S).card := by
  classical
  let T := G.induce (S : Set V)
  have hIso (x : ↥(S : Set V)) : (T.neighborFinset x).map (Function.Embedding.subtype _) =
      localNeighbors G S x.val := by
    ext y
    simp only [mem_map,Function.Embedding.subtype_apply,mem_neighborFinset,mem_filter,localNeighbors]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,hu⟩
    rintro ⟨hy,hxy⟩
    exact ⟨⟨y,hy⟩,hxy,rfl⟩
  have hD (x : ↥(S : Set V)) : T.degree x=(localNeighbors G S x.val).card := by
    rw [← hIso,card_map]
    rfl
  have hSum : across G S S=∑ x : ↥(S : Set V), T.degree x := by
    unfold across
    refine sum_bij (fun x hx => ⟨x,hx⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro x hx y hy he
      exact congrArg Subtype.val he
    · intro y _
      exact ⟨y.val,y.property,rfl⟩
    intro x hx
    exact (hD ⟨x,hx⟩).symm
  rw [hSum,T.sum_degrees_eq_twice_card_edges,internal_card]

theorem across_compl_degree (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ x ∈ univ \ A, G.degree x=2*(internalEdges G (univ \ A)).card + across G (univ \ A) A := by
  let B := (univ : Finset V) \ A
  have hSplit (x : V) : G.neighborFinset x=localNeighbors G B x ∪ localNeighbors G A x := by
    ext y
    simp only [mem_neighborFinset,mem_union,localNeighbors,mem_filter]
    have h : y ∈ B ↔ y ∉ A := by simp [B]
    rw [h]
    tauto
  have hh (x : V) : G.degree x=(localNeighbors G B x).card+(localNeighbors G A x).card := by
    rw [SimpleGraph.degree,hSplit,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro y hy hy'
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy').1
  simp_rw [hh]
  rw [sum_add_distrib,show (∑ x ∈ univ \ A,(localNeighbors G B x).card)=across G B B from rfl,
    sum_internal_degrees]
  rfl

theorem across_le_product (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    across G A B≤A.card*B.card := by
  have h := sum_le_sum (s:=A) (fun x _ => card_le_card (filter_subset (G.Adj x) B))
  rwa [sum_const,smul_eq_mul] at h

theorem across_missing (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ x ∈ A,(B \ localNeighbors G B x).card)+across G A B=A.card*B.card := by
  unfold across
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ A, B.card := sum_congr rfl (fun x _ => card_sdiff_add_card_eq_card (filter_subset (G.Adj x) B))
    _ = _ := by rw [sum_const,smul_eq_mul]

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {A B : Finset V}
local notation "nV" => Fintype.card V

theorem heavy_sizes {a b e n : ℕ} (hn : 318*q≤n) (hq : 2≤q) (hs : a+b=n)
    (h₁ : 2*e≤n*a) (h₂ : e≤a*b+(2*q-2)*a) (he : edgesTuran (n-2) 2+3≤e) :
    2*n≤5*a ∧ 2*n≤5*b := by
  have hn' : 636≤n := by omega
  have hSq : n^2≤4*e+4*n := by
    have h := Nat.div_add_mod ((n-2)^2) 4
    have h' := Nat.mod_lt ((n-2)^2) (by decide : 0<(4:ℕ))
    rw [← turan_two_floor] at h
    have hi : (n-2)+2=n := by omega
    have hi' := congrArg (·^2) hi
    nlinarith only [h,h',he,hi,hi']
  constructor
  · by_contra! hh
    have h := Nat.mul_le_mul_right (2*n) hh.le
    have h' := Nat.mul_le_mul_right n (show 20≤n by omega)
    have ht := Nat.mul_lt_mul_of_pos_right (show 20<n by omega) (show 0<n by omega)
    nlinarith only [h,h',ht,hSq,h₁]
  by_contra! hh
  have ha : 3*n≤5*a := by omega
  let g := 5*a-3*n
  have hg : 5*a=3*n+g := by omega
  have hgb : 5*b+g=2*n := by omega
  have h₃ : 25*(a*b)≤6*n^2 := by
    have h := congrArg ((5*b)*·) hg
    have h' := congrArg ((3*n)*·) hgb
    have h'' := Nat.mul_le_mul_left g (show 5*b≤3*n by omega)
    dsimp only at h h'
    nlinarith only [h,h',h'']
  have hz : 150*((2*q-2)*a)≤n^2 := by
    have h := Nat.mul_le_mul (show 150*(2*q-2)≤n by omega) (show a≤n by omega)
    simpa only [mul_assoc,pow_two] using h
  have ht := Nat.mul_lt_mul_of_pos_right (show 300<n by omega) (show 0<n by omega)
  nlinarith only [hSq,h₃,hz,ht,Nat.mul_le_mul_left 150 h₂]

theorem balanced_product_cap {a b n : ℕ} (h : a+b=n) : a*b≤edgesTuran n 2 := by
  rw [turan_two_floor]
  apply (Nat.le_div_iff_mul_le (by decide : 0<(4:ℕ))).mpr
  rw [← h]
  have he : ((a*b*4 : ℕ) : ℤ) ≤ (((a+b)^2 : ℕ) : ℤ) := by
    push_cast
    nlinarith only [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast he

def missedIn (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (x : V) :=
  B \ localNeighbors G B x

def reliable (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  A.filter (fun x => (missedIn G B x).card≤nV/8)

def offSides (A B : Finset V) := (univ : Finset V) \ (A ∪ B)

structure OddCut (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (A B : Finset V) : Prop where
  strong : StrongSides G A B (6*q+2)
  few : 8*(offSides A B).card+8≤nV
  wide_left : 2*nV≤5*(A.card+(offSides A B).card)
  wide_right : 2*nV≤5*(B.card+(offSides A B).card)
  good_left : ∀ x ∈ A, (missedIn G B x).card≤nV/8
  good_right : ∀ x ∈ B, (missedIn G A x).card≤nV/8

theorem missedIn_mono (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (h : A ⊆ B) (x : V) :
    missedIn G A x ⊆ missedIn G B x := by
  intro y hy
  have hh := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨h hh.1,fun hy' => hh.2 (mem_filter.mpr ⟨hh.1,(mem_filter.mp hy').2⟩)⟩

theorem reliable_cut (hn : 318*q≤nV) (hq : 2≤q)
    (hab : Disjoint A B) (hab' : A ∪ B=univ)
    (hwide₁ : 2*nV≤5*A.card) (hwide₂ : 2*nV≤5*B.card)
    (hMissing : 5*(A.card*B.card-across G A B)≤12*q*nV) :
    OddCut G q (reliable G A B) (reliable G B A) := by
  classical
  let C := reliable G A B
  let D := reliable G B A
  let X := A \ C
  let Y := B \ D
  let W := offSides C D
  have hc : C ⊆ A := filter_subset _ _
  have hd : D ⊆ B := filter_subset _ _
  have hW : W=X ∪ Y := by
    ext x
    have hAll : x ∈ A ∨ x ∈ B := mem_union.mp (hab'.symm ▸ mem_univ x)
    have hn₁ : x ∈ C → x ∈ A := fun hx => hc hx
    have hn₂ : x ∈ D → x ∈ B := fun hx => hd hx
    have hn₃ : ¬(x ∈ A ∧ x ∈ B) := fun h => disjoint_left.mp hab h.1 h.2
    simp only [W,X,Y,offSides,mem_sdiff,mem_union,mem_univ,true_and]
    tauto
  have hSum : W.card=X.card+Y.card := by
    rw [hW,card_union_of_disjoint (hab.mono sdiff_subset sdiff_subset)]
  have hc' : nV*X.card ≤ 8*(∑ x ∈ A,(missedIn G B x).card) := by
    have h (x) (hx : x ∈ X) : nV ≤ 8*(missedIn G B x).card := by
      have hh := mem_sdiff.mp hx
      have hh' : nV/8 < (missedIn G B x).card :=
        Nat.lt_of_not_ge (fun he => hh.2 (mem_filter.mpr ⟨hh.1,he⟩))
      omega
    have hh := sum_le_sum h
    rw [sum_const,smul_eq_mul,← mul_sum,mul_comm X.card nV] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset))
  have hd' : nV*Y.card ≤ 8*(∑ y ∈ B,(missedIn G A y).card) := by
    have h (y) (hy : y ∈ Y) : nV ≤ 8*(missedIn G A y).card := by
      have hh := mem_sdiff.mp hy
      have hh' : nV/8 < (missedIn G A y).card :=
        Nat.lt_of_not_ge (fun he => hh.2 (mem_filter.mpr ⟨hh.1,he⟩))
      omega
    have hh := sum_le_sum h
    rw [sum_const,smul_eq_mul,← mul_sum,mul_comm Y.card nV] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset))
  have haMissing := across_missing G A B
  have hbMissing := across_missing G B A
  change (∑ x ∈ A,(missedIn G B x).card)+across G A B=_ at haMissing
  change (∑ x ∈ B,(missedIn G A x).card)+across G B A=_ at hbMissing
  rw [across_comm G B A,mul_comm B.card A.card] at hbMissing
  have hCut : 5*W.card≤192*q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<nV by omega)
    rw [hSum]
    have h₁ : ∑ x ∈ A,(missedIn G B x).card=A.card*B.card-across G A B := by change _+_=_ at haMissing; omega
    have h₂ : ∑ x ∈ B,(missedIn G A x).card=A.card*B.card-across G A B := by change _+_=_ at hbMissing; omega
    rw [h₁] at hc'
    rw [h₂] at hd'
    nlinarith only [hc',hd',hMissing]
  have hFew : 8*W.card+8≤nV := by omega
  have hSum₁ := card_sdiff_add_card_eq_card hc
  have hSum₂ := card_sdiff_add_card_eq_card hd
  change X.card+C.card=A.card at hSum₁
  change Y.card+D.card=B.card at hSum₂
  have hwideC : 2*nV≤5*(C.card+W.card) := by omega
  have hwideD : 2*nV≤5*(D.card+W.card) := by omega
  have hgoodC (x : V) (hx : x ∈ C) : (missedIn G D x).card≤nV/8 :=
    (card_le_card (missedIn_mono G hd x)).trans (mem_filter.mp hx).2
  have hgoodD (x : V) (hx : x ∈ D) : (missedIn G C x).card≤nV/8 :=
    (card_le_card (missedIn_mono G hc x)).trans (mem_filter.mp hx).2
  have hRich (C D : Finset V) (hWide : 2*nV≤5*(D.card+W.card))
      (hGood : ∀ x ∈ C, (missedIn G D x).card≤nV/8) :
      ∀ x ∈ C, ∀ y ∈ C, x≠y →
        6*q+2≤(localNeighbors G D x ∩ localNeighbors G D y).card := by
    intro x hx y hy _
    let N := localNeighbors G D x ∩ localNeighbors G D y
    have hSub : D ⊆ N ∪ missedIn G D x ∪ missedIn G D y := by
      intro z hz
      by_cases hx' : z ∈ localNeighbors G D x
      · by_cases hy' : z ∈ localNeighbors G D y
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx',hy'⟩))
        exact mem_union_right _ (mem_sdiff.mpr ⟨hz,hy'⟩)
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hz,hx'⟩))
    have hC := (card_le_card hSub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h₁ := hGood x hx
    have h₂ := hGood y hy
    change 6*q+2≤N.card
    omega
  have hC : 6*q+2≤C.card := by omega
  have hD : 6*q+2≤D.card := by omega
  exact ⟨⟨hab.mono hc hd,hC,hD,hRich C D hwideD hgoodC,hRich D C hwideC hgoodD⟩,
    hFew,hwideC,hwideD,hgoodC,hgoodD⟩

theorem find_odd_cut (hq : 2≤q) (hn : 318*q≤nV)
    (hNC : ¬HasCycleLen (2*q+1) G) (he : edgesTuran (nV-2) 2+3≤G.edgeFinset.card) :
    ∃ A B, OddCut G q A B := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset v
  let B := univ \ A
  have hab : Disjoint A B := disjoint_sdiff
  have hab' : A ∪ B=univ := union_sdiff_of_subset (subset_univ _)
  have hs : A.card+B.card=nV := by rw [← card_union_of_disjoint hab,hab',card_univ]
  have hDegree (x : V) : G.degree x≤A.card := (G.degree_le_maxDegree x).trans_eq hv
  have hsum := sum_le_sum (s:=univ) (fun x _ => hDegree x)
  rw [G.sum_degrees_eq_twice_card_edges,sum_const,smul_eq_mul,card_univ] at hsum
  have hD := sum_le_sum (s:=B) (fun x _ => hDegree x)
  rw [sum_const,smul_eq_mul,mul_comm B.card] at hD
  have hC := across_compl_degree G A
  change ∑ x ∈ B,G.degree x=2*(internalEdges G B).card+across G B A at hC
  have hE := edge_split_set G A
  change G.edgeFinset.card=(G.induce (B : Set V)).edgeFinset.card+(G.induce (A : Set V)).edgeFinset.card+
    across G B A at hE
  rw [← internal_card,← internal_card] at hE
  have hP := across_le_product G B A
  rw [mul_comm B.card] at hP
  have hN := local_path_free_cap hNC (by omega) v (S:=A) Subset.rfl
  have hUpper : G.edgeFinset.card ≤ A.card*B.card+(2*q-2)*A.card := by omega
  obtain ⟨ha,hb⟩ := heavy_sizes hn hq hs hsum hUpper he
  have hTur := balanced_product_cap hs
  have hInc := turan_two_drop (n:=nV+1) (by omega)
  rw [show nV+1-1=nV by omega,show nV+1-3=nV-2 by omega,show nV+1-2=nV-1 by omega] at hInc
  have hz : A.card*B.card-across G B A ≤ 2*((2*q-2)*A.card)+2*(nV-1) := by omega
  have hd : 5*(A.card*B.card-across G A B) ≤ 12*q*nV := by
    rw [← across_comm G B A]
    have ha' : 5*A.card ≤ 3*nV := by omega
    have ht := Nat.mul_le_mul_left (2*(2*q-2)) ha'
    have hn₀ := congrArg (· * nV) (Nat.sub_add_cancel (show 2≤2*q by omega))
    dsimp only at hn₀
    nlinarith only [Nat.mul_le_mul_left 5 hz,ht,hn₀,Nat.mul_le_mul_left 10 (Nat.sub_le nV 1)]
  exact ⟨_,_,reliable_cut hn hq hab hab' ha hb hd⟩

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q R : ℕ} {A B C D : Finset V}
variable {x y z : V}
local notation "nV" => Fintype.card V

theorem strong_neighbors (h : StrongSides G A B R) (hR : 2≤R) (hx : x∈A) :
    R≤(localNeighbors G B x).card := by
  obtain ⟨z,hz,hn⟩ := find_outside (show ({x} : Finset V).card<A.card by
    rw [card_singleton]; exact lt_of_lt_of_le hR h.2.1)
  exact (h.2.2.2.1 x hx z hz (fun he => hn (he ▸ mem_singleton_self _))).trans (card_le_card inter_subset_left)

theorem odd_no_same_side_edge (hNC : ¬HasCycleLen (2*q+1) G) (hq : 2≤q)
    (h : StrongSides G A B (6*q+2)) (hx : x∉B) (hy : y∉B) (he : G.Adj x y)
    (hx' : 2≤(localNeighbors G B x).card) (hy' : 2≤(localNeighbors G B y).card) : False := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<(localNeighbors G B x).card by omega)
  obtain ⟨v,hv,hvn⟩ := find_outside (show ({u} : Finset V).card < (localNeighbors G B y).card by
    rw [card_singleton]; exact hy')
  obtain ⟨huB,huX⟩ := mem_filter.mp hu
  obtain ⟨hvB,hvY⟩ := mem_filter.mp hv
  have huv : u≠v := fun he => hvn (he ▸ mem_singleton_self _)
  have hP := strong_even_path h.swap huB hvB huv (m:=q-1) (F:={x,y})
    (by omega) (by have h₂ : ({x,y} : Finset V).card≤2 := card_le_two; omega)
  have hP₁ := path_prepend hP huX (fun hh => hx (hh.symm ▸ hvB))
    (show u∉({y} : Finset V) from fun hh => hy ((mem_singleton.mp hh) ▸ huB))
  have hP₂ := path_append hP₁ hvY.symm he.ne (notMem_empty _)
  rw [show 2*(q-1)+1+1=2*q by omega] at hP₂
  have hC := path_close hP₂ he.symm
  exact hNC hC

theorem strong_side_independent (hNC : ¬HasCycleLen (2*q+1) G) (hq : 2≤q)
    (h : StrongSides G A B (6*q+2)) (hx : x∈A) (hy : y∈A) : ¬G.Adj x y := by
  intro he
  exact odd_no_same_side_edge hNC hq h (fun hx' => disjoint_left.mp h.1 hx hx')
    (fun hy' => disjoint_left.mp h.1 hy hy') he
    ((by omega : 2≤6*q+2).trans (strong_neighbors h (by omega) hx))
    ((by omega : 2≤6*q+2).trans (strong_neighbors h (by omega) hy))

theorem no_contact_both (hNC : ¬HasCycleLen (2*q+1) G) (hq : 2≤q)
    (h : StrongSides G A B (6*q+2)) :
    ¬((localNeighbors G A x).Nonempty ∧ (localNeighbors G B x).Nonempty) := by
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  obtain ⟨huA,huX⟩ := mem_filter.mp hu
  obtain ⟨hvB,hvX⟩ := mem_filter.mp hv
  have hP := strong_odd_path h huA hvB (m:=q-1) (F:={x})
    (by omega) (by rw [card_singleton]; omega)
  have hP' := path_prepend hP huX hvX.ne (notMem_empty _)
  rw [show 2*(q-1)+1+1=2*q by omega] at hP'
  have hC := path_close hP' hvX.symm
  exact hNC hC

def lowVertices (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  univ.filter (fun x => (localNeighbors G (A ∪ B) x).card≤1)

def aboveLow (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  univ \ lowVertices G A B

structure HighPartition (G : SimpleGraph V) [DecidableRel G.Adj] (A B C D : Finset V) : Prop where
  apart : Disjoint C D
  union : C ∪ D=aboveLow G A B
  includes_left : A ⊆ C
  includes_right : B ⊆ D
  no_left : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y
  no_right : ∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y
  contact_left : ∀ x ∈ C, 2≤(localNeighbors G B x).card
  contact_right : ∀ x ∈ D, 2≤(localNeighbors G A x).card

theorem low_outside (h : StrongSides G A B (6*q+2)) :
    lowVertices G A B ⊆ offSides A B := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro he
  have hc : (localNeighbors G (A ∪ B) x).card≤1 := (mem_filter.mp hx).2
  rcases mem_union.mp he with ha|hb
  · have hδ := strong_neighbors h (by omega) ha
    have hSub : localNeighbors G B x ⊆ localNeighbors G (A ∪ B) x :=
      filter_subset_filter _ subset_union_right
    have h' := (card_le_card hSub).trans hc
    omega
  have hδ := strong_neighbors h.swap (by omega) hb
  have hSub : localNeighbors G A x ⊆ localNeighbors G (A ∪ B) x :=
    filter_subset_filter _ subset_union_left
  have h' := (card_le_card hSub).trans hc
  omega

theorem high_partition (hq : 2≤q) (hNC : ¬HasCycleLen (2*q+1) G) (h : StrongSides G A B (6*q+2)) :
    ∃ C D, HighPartition G A B C D := by
  classical
  let S := aboveLow G A B
  let C := S.filter (fun x => (localNeighbors G B x).Nonempty)
  let D := S \ C
  have hSubC : C ⊆ S := filter_subset _ _
  have hSubD : D ⊆ S := sdiff_subset
  have hApart : Disjoint C D := disjoint_sdiff
  have hUnion : C ∪ D=S := union_sdiff_of_subset hSubC
  have hab : A ∪ B ⊆ S := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun hy => (mem_sdiff.mp (low_outside h hy)).2 hx⟩
  have hA : A ⊆ C := fun x hx => mem_filter.mpr ⟨hab (mem_union_left _ hx),
    card_pos.mp ((show 0<6*q+2 by positivity).trans_le (strong_neighbors h (by omega) hx))⟩
  have hB : B ⊆ D := fun x hx => mem_sdiff.mpr ⟨hab (mem_union_right _ hx),fun hx' => by
    obtain ⟨y,hy⟩ := (mem_filter.mp hx').2
    obtain ⟨hyB,he⟩ := mem_filter.mp hy
    exact strong_side_independent hNC hq h.swap hx hyB he⟩
  have hCover (x : V) (hx : x∈S) : 2≤(localNeighbors G (A ∪ B) x).card := by
    have h' : ¬ (localNeighbors G (A ∪ B) x).card≤1 :=
      fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    omega
  have hLeft (x) (hx : x∈C) : 2≤(localNeighbors G B x).card := by
    have hno : ¬(localNeighbors G A x).Nonempty := fun he =>
      no_contact_both hNC hq h ⟨he,(mem_filter.mp hx).2⟩
    have hEq : localNeighbors G (A ∪ B) x=localNeighbors G B x := by
      ext z
      simp only [localNeighbors,mem_filter,mem_union]
      exact ⟨fun ⟨hz,he⟩ => ⟨hz.resolve_left (fun hz' => hno ⟨z,mem_filter.mpr ⟨hz',he⟩⟩),he⟩,
        fun ⟨hz,he⟩ => ⟨Or.inr hz,he⟩⟩
    exact hEq ▸ hCover x (hSubC hx)
  have hRight (x) (hx : x∈D) : 2≤(localNeighbors G A x).card := by
    have hno : ¬(localNeighbors G B x).Nonempty := fun he =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hSubD hx,he⟩)
    have hEq : localNeighbors G (A ∪ B) x=localNeighbors G A x := by
      ext z
      simp only [localNeighbors,mem_filter,mem_union]
      exact ⟨fun ⟨hz,he⟩ => ⟨hz.resolve_right (fun hz' => hno ⟨z,mem_filter.mpr ⟨hz',he⟩⟩),he⟩,
        fun ⟨hz,he⟩ => ⟨Or.inl hz,he⟩⟩
    exact hEq ▸ hCover x (hSubD hx)
  refine ⟨C,D,hApart,hUnion,hA,hB,?_ ,?_ ,hLeft,hRight⟩
  · intro x hx y hy he
    exact odd_no_same_side_edge hNC hq h (fun hx' => disjoint_left.mp hApart hx (hB hx'))
      (fun hy' => disjoint_left.mp hApart hy (hB hy')) he (hLeft x hx) (hLeft y hy)
  intro x hx y hy he
  exact odd_no_same_side_edge hNC hq h.swap (fun hx' => disjoint_left.mp hApart (hA hx') hx)
    (fun hy' => disjoint_left.mp hApart (hA hy') hy) he (hRight x hx) (hRight y hy)

theorem low_degree_bound {x : V} (hx : x ∈ lowVertices G A B) (hxU : x∈offSides A B) :
    G.degree x≤(offSides A B).card := by
  let X := localNeighbors G (A ∪ B) x
  let Y := localNeighbors G (offSides A B) x
  have hXY : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z hx hy
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
  have hEq : G.neighborFinset x=X ∪ Y := by
    ext z
    simp only [mem_neighborFinset,mem_union,X,Y,localNeighbors,offSides,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hxlow : X.card≤1 := (mem_filter.mp hx).2
  have hSub : Y ⊆ (offSides A B).erase x := fun z hz =>
    mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm,(mem_filter.mp hz).1⟩
  have hY := card_le_card hSub
  rw [card_erase_of_mem hxU] at hY
  have hPos := card_pos.mpr ⟨x,hxU⟩
  rw [SimpleGraph.degree,hEq,card_union_of_disjoint hXY]
  omega

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {A B C D : Finset V}
local notation "nV" => Fintype.card V
local notation "L" => lowVertices G A B
local notation "R" => offSides A B
local notation "E" => aboveLow G A B

theorem across_pairs (G : SimpleGraph V) [DecidableRel G.Adj] (C D : Finset V) :
    ((C ×ˢ D).filter (fun p : V × V => G.Adj p.1 p.2)).card=across G C D := by
  rw [card_filter,sum_product]
  unfold across
  apply sum_congr rfl
  intro x _
  rw [localNeighbors,card_filter]

theorem across_nonedge_pairs (G : SimpleGraph V) [DecidableRel G.Adj] (C D : Finset V) :
    ((C ×ˢ D).filter (fun p : V × V => ¬G.Adj p.1 p.2)).card=C.card*D.card-across G C D := by
  have h := card_filter_add_card_filter_not (s:=C ×ˢ D) (fun p : V × V => G.Adj p.1 p.2)
  rw [across_pairs,card_product] at h
  omega

theorem high_edge_count (h : HighPartition G A B C D) :
    (internalEdges G E).card=across G C D := by
  classical
  let X := (C ×ˢ D).filter (fun p : V × V => G.Adj p.1 p.2)
  have hEq : X.image (fun p => s(p.1,p.2))=internalEdges G E := by
    ext P
    refine P.ind ?_
    intro a b
    rw [internalEdges,mem_inter,mem_edgeFinset,mem_edgeSet,mk_mem_sym2_iff,← h.union]
    constructor
    · intro he
      obtain ⟨⟨x,y⟩,he,heq⟩ := mem_image.mp he
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp he).1
      have hxy := (mem_filter.mp he).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hxy,mem_union_left _ hx,mem_union_right _ hy⟩
      exact ⟨hxy.symm,mem_union_right _ hy,mem_union_left _ hx⟩
    rintro ⟨hab,ha,hb⟩
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact (h.no_left _ ha _ hb hab).elim
    · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩
    · exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hab.symm⟩,
        Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
    exact (h.no_right _ ha _ hb hab).elim
  have hinj : Set.InjOn (fun p : V × V => s(p.1,p.2)) ↑X := by
    intro x hx y hy he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    have hx' := (mem_product.mp (mem_filter.mp hx).1).1
    have hy' := (mem_product.mp (mem_filter.mp hy).1).2
    exact (disjoint_left.mp h.apart hx' (h₁.symm ▸ hy')).elim
  rw [← hEq,card_image_of_injOn hinj,across_pairs]

theorem high_size (h : HighPartition G A B C D) : C.card+D.card=nV-(L).card := by
  rw [← card_union_of_disjoint h.apart,h.union,aboveLow,card_sdiff_of_subset (subset_univ _),card_univ]

theorem low_remove_budget (h : StrongSides G A B (6*q+2)) :
    G.edgeFinset.card ≤ (internalEdges G E).card+(L).card*(R).card := by
  have h₁ := sum_le_sum (s:=L) (fun x hx => low_degree_bound hx (low_outside h hx))
  rw [sum_const,smul_eq_mul] at h₁
  have hComp : univ \ E=L := by ext x; simp [aboveLow]
  have h₂ := across_compl_degree G E
  rw [hComp] at h₂
  have h₃ := edge_split_set G E
  change G.edgeFinset.card=(G.induce ((univ \ E : Finset V) : Set V)).edgeFinset.card+
    (G.induce (E : Set V)).edgeFinset.card+across G (univ \ E) E at h₃
  rw [← internal_card,← internal_card,hComp] at h₃
  omega

theorem at_most_two_low (hc : OddCut G q A B)
    (h : HighPartition G A B C D) (he : edgesTuran (nV-2) 2+3≤G.edgeFinset.card) :
    (L).card≤2 := by
  have h₀ := low_remove_budget hc.strong
  rw [high_edge_count h] at h₀
  have hcap := across_le_product G C D
  have h₁ := balanced_product_cap (high_size h)
  by_contra! hL
  have hSub := card_le_card (low_outside hc.strong)
  have hFew := hc.few
  have hR : 6*(R).card≤nV-(L).card := by omega
  have h₄ : 2*((L).card*(R).card)≤((L).card-2)*(nV-(L).card) := by
    have hM := Nat.mul_le_mul (show (L).card≤3*((L).card-2) by omega) (Nat.le_refl (2*(R).card))
    have hM' := Nat.mul_le_mul_left ((L).card-2) hR
    nlinarith only [hM,hM']
  have h₂ := grouped_increment (by decide : 0<(2:ℕ)) (nV-(L).card) ((L).card-2)
  have hLcap : (L).card≤nV := card_le_univ _
  rw [show nV-(L).card+((L).card-2)=nV-2 by omega] at h₂
  norm_num only [Nat.reduceSub,Nat.mul_one] at h₂
  omega

theorem missed_one_low (hc : OddCut G q A B) (h : HighPartition G A B C D)
    (he : edgesTuran (nV-2) 2+3≤G.edgeFinset.card) (hL : (L).card=1) :
    C.card*D.card-across G C D+3≤nV/2+(R).card := by
  have h₀ := low_remove_budget hc.strong
  rw [high_edge_count h,hL,one_mul] at h₀
  have hcap := across_le_product G C D
  have h₁ := balanced_product_cap (high_size h)
  rw [hL] at h₁
  have hn : 2≤nV := by have := hc.few; omega
  have hInc := turan_increment (n:=nV-2) (by decide : 0<(2:ℕ))
  rw [show nV-2+1=nV-1 by omega] at hInc
  have hStep : nV-2-(nV-2)/2≤nV/2 := by omega
  omega

theorem missed_two_low (hc : OddCut G q A B) (h : HighPartition G A B C D)
    (he : edgesTuran (nV-2) 2+3≤G.edgeFinset.card) (hL : (L).card=2) :
    C.card*D.card-across G C D+3≤2*(R).card := by
  have h₀ := low_remove_budget hc.strong
  rw [high_edge_count h,hL] at h₀
  have hcap := across_le_product G C D
  have h₁ := balanced_product_cap (high_size h)
  rw [hL] at h₁
  omega

theorem pair_common_from_cut (G : SimpleGraph V) [DecidableRel G.Adj] (C D : Finset V)
    (x y : V) (hx : x∈C) (hy : y∈C) (hne : x≠y) :
    D.card ≤ (localNeighbors G D x ∩ localNeighbors G D y).card+
      (C.card*D.card-across G C D) := by
  let N := localNeighbors G D x ∩ localNeighbors G D y
  have hSub : D ⊆ N ∪ missedIn G D x ∪ missedIn G D y := by
    intro w hw
    by_cases hx' : w∈localNeighbors G D x
    · by_cases hy' : w∈localNeighbors G D y
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx',hy'⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hy'⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hw,hx'⟩))
  have h₁ := (card_le_card hSub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h₂ := sum_le_sum_of_subset (show ({x,y} : Finset V) ⊆ C from insert_subset hx (singleton_subset_iff.mpr hy))
    (f:=fun x => (missedIn G D x).card)
  rw [sum_pair hne] at h₂
  have h₃ := across_missing G C D
  change (∑ x ∈ C,(missedIn G D x).card)+across G C D=_ at h₃
  have hM : (∑ x ∈ C,(missedIn G D x).card)=C.card*D.card-across G C D := by omega
  rw [hM] at h₂
  change D.card≤N.card+_
  omega

theorem strong_high_two_low (hq : 2≤q) (hn : 318*q≤nV)
    (hc : OddCut G q A B) (h : HighPartition G A B C D)
    (he : edgesTuran (nV-2) 2+3≤G.edgeFinset.card) (hL : (L).card=2) :
    StrongSides G C D (6*q+2) := by
  have hf := hc.few
  have hA := hc.wide_left
  have hB := hc.wide_right
  have ha := card_le_card h.includes_left
  have hb := card_le_card h.includes_right
  have hM := missed_two_low hc h he hL
  have hM' : D.card*C.card-across G D C+3≤2*(R).card := by
    rwa [mul_comm D.card,across_comm G D C]
  refine ⟨h.apart,by omega,by omega,?_ ,?_⟩
  · intro x hx y hy hn'
    have h' := pair_common_from_cut G C D x y hx hy hn'
    omega
  intro x hx y hy hn'
  have h' := pair_common_from_cut G D C x y hx hy hn'
  omega

theorem opposite_missing_sum (h : HighPartition G A B C D) (x y : V) (hx : x∈C) (hy : y∈D) :
    (missedIn G B x).card+(missedIn G A y).card ≤ C.card*D.card-across G C D+1 := by
  classical
  let X := (missedIn G B x).image (Prod.mk x)
  let Y := (missedIn G A y).image (fun z => (z,y))
  let W := (C ×ˢ D).filter (fun p : V × V => ¬G.Adj p.1 p.2)
  have hX : X ⊆ W := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hun⟩ := mem_sdiff.mp hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,h.includes_right hu⟩,fun he => hun (mem_filter.mpr ⟨hu,he⟩)⟩
  have hY : Y ⊆ W := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hun⟩ := mem_sdiff.mp hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h.includes_left hu,hy⟩,fun he => hun (mem_filter.mpr ⟨hu,he.symm⟩)⟩
  have hI : X ∩ Y ⊆ {(x,y)} := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_inter.mp hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,he⟩ := mem_image.mp hv
    have hsnd : u=y := congrArg Prod.snd he.symm
    exact mem_singleton.mpr (Prod.ext rfl hsnd)
  have hUnion := card_le_card (union_subset hX hY)
  have hInter := card_le_card hI
  rw [card_singleton] at hInter
  have h := card_union_add_card_inter X Y
  have hX' : X.card=(missedIn G B x).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hY' : Y.card=(missedIn G A y).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  rw [hX',hY'] at h
  have hW : W.card=C.card*D.card-across G C D := across_nonedge_pairs G C D
  omega

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {A B C D : Finset V}
local notation "nV" => Fintype.card V

theorem take_neighbor_avoiding (G : SimpleGraph V) [DecidableRel G.Adj]
    {S A : Finset V} (hs : S ⊆ A) {u x : V} {K : ℕ} (hu : (missedIn G A u).card≤K)
    (hN : K+1<S.card) : ∃ v∈S, v≠x ∧ G.Adj u v := by
  have hC := card_insert_le x (missedIn G A u)
  obtain ⟨v,hv,hn⟩ := find_outside (show (insert x (missedIn G A u)).card<S.card by omega)
  refine ⟨v,hv,fun he => hn (he.symm ▸ mem_insert_self _ _),?_⟩
  by_contra he
  have hM : v∈missedIn G A u := mem_sdiff.mpr ⟨hs hv,fun h => he (mem_filter.mp h).2⟩
  exact hn (mem_insert_of_mem hM)

theorem one_low_opposite_path (hq : 2≤q) (cut : OddCut G q A B)
    (partition : HighPartition G A B C D) (he : edgesTuran (nV-2) 2+3≤G.edgeFinset.card)
    (hL : (lowVertices G A B).card=1)
    {x y z : V} (hx : x∈C) (hy : y∈D) (hz : z∈lowVertices G A B) :
    InteriorPath G x y (2*q-1) {z} := by
  classical
  let X := localNeighbors G B x
  let Y := localNeighbors G A y
  have hX : 2≤X.card := partition.contact_left _ hx
  have hY : 2≤Y.card := partition.contact_right _ hy
  have hzout := low_outside cut.strong hz
  have hxz : x≠z := fun h => (mem_sdiff.mp (partition.union ▸ mem_union_left D hx)).2 (h.symm ▸ hz)
  have hyz : y≠z := fun h => (mem_sdiff.mp (partition.union ▸ mem_union_right C hy)).2 (h.symm ▸ hz)
  have hxy : x≠y := fun h => disjoint_left.mp partition.apart hx (h.symm ▸ hy)
  have hPair : ∃ u∈X, ∃ v∈Y, u≠y ∧ v≠x ∧
      InteriorPath G u v (2*q-3) (insert x (insert y {z})) := by
    by_cases hq' : q=2
    · have hM := missed_one_low cut partition he hL
      have hTwo := opposite_missing_sum partition _ _ hx hy
      have hX' := card_sdiff_add_card_eq_card (filter_subset _ _ : X ⊆ B)
      have hY' := card_sdiff_add_card_eq_card (filter_subset _ _ : Y ⊆ A)
      change (missedIn G B x).card+X.card=B.card at hX'
      change (missedIn G A y).card+Y.card=A.card at hY'
      have hAB := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
      rw [card_union_of_disjoint cut.strong.1,card_univ] at hAB
      change (offSides A B).card+(A.card+B.card)=nV at hAB
      have hF := cut.few
      have hLarge : nV/8+1<X.card ∨ nV/8+1<Y.card := by omega
      have hUV : ∃ u∈X, ∃ v∈Y, u≠y ∧ v≠x ∧ G.Adj u v := by
        rcases hLarge with hX''|hY''
        · obtain ⟨v,hv,hvn⟩ := find_outside (show ({x} : Finset V).card<Y.card by rw [card_singleton]; omega)
          obtain ⟨u,hu,hun,heu⟩ := take_neighbor_avoiding G (filter_subset _ _) (cut.good_left _ (mem_filter.mp hv).1)
            (x:=y) hX''
          exact ⟨u,hu,v,hv,hun,fun h => hvn (h.symm ▸ mem_singleton_self _),heu.symm⟩
        obtain ⟨u,hu,hun⟩ := find_outside (show ({y} : Finset V).card<X.card by rw [card_singleton]; omega)
        obtain ⟨v,hv,hvn,hev⟩ := take_neighbor_avoiding G (filter_subset _ _) (cut.good_right _ (mem_filter.mp hu).1)
          (x:=x) hY''
        exact ⟨u,hu,v,hv,fun h => hun (h.symm ▸ mem_singleton_self _),hvn,hev⟩
      obtain ⟨u,hu,v,hv,hun,hvn,hEnd⟩ := hUV
      refine ⟨u,hu,v,hv,hun,hvn,⟨[],by simp [hq'],?_ ,?_ ,by simp⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨hEnd,List.IsChain.singleton _⟩
      simp [hEnd.ne]
    obtain ⟨u,hu,hun⟩ := find_outside (show ({y} : Finset V).card<X.card by rw [card_singleton]; omega)
    obtain ⟨v,hv,hvn⟩ := find_outside (show ({x} : Finset V).card<Y.card by rw [card_singleton]; omega)
    have hCap : (insert x (insert y ({z} : Finset V))).card+2*(q-2)+1≤6*q+2 := by
      have h₀ := card_insert_le x (insert y ({z} : Finset V))
      have h₁ := card_insert_le y ({z} : Finset V)
      rw [card_singleton] at h₁
      omega
    have hP := strong_odd_path cut.strong.swap (mem_filter.mp hu).1 (mem_filter.mp hv).1 (m:=q-2) (by omega) hCap
    rw [show 2*(q-2)+1=2*q-3 by omega] at hP
    exact ⟨u,hu,v,hv,fun h => hun (h.symm ▸ mem_singleton_self _),
      fun h => hvn (h.symm ▸ mem_singleton_self _),hP⟩
  obtain ⟨u,hu,v,hv,hun,hvn,hP⟩ := hPair
  have huz : u≠z := fun hh => (mem_sdiff.mp hzout).2 (mem_union_right _ (hh ▸ (mem_filter.mp hu).1))
  have hvz : v≠z := fun hh => (mem_sdiff.mp hzout).2 (mem_union_left _ (hh ▸ (mem_filter.mp hv).1))
  have hP₁ := path_prepend hP (mem_filter.mp hu).2 hvn.symm (show u∉insert y ({z} : Finset V) by simp [hun,huz])
  have hP₂ := path_append hP₁ (mem_filter.mp hv).2.symm hxy (show v∉({z} : Finset V) by simpa using hvz)
  simpa only [show 2*q-3+1+1=2*q-1 by omega] using hP₂

theorem forbid_low_both_contacts (hq : 2≤q) (hNC : ¬HasCycleLen (2*q+1) G) (z : V)
    (hPaths : ∀ x∈C, ∀ y∈D, InteriorPath G x y (2*q-1) {z}) :
    ¬((localNeighbors G C z).Nonempty ∧ (localNeighbors G D z).Nonempty) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  obtain ⟨hxC,hxz⟩ := mem_filter.mp hx
  obtain ⟨hyD,hyz⟩ := mem_filter.mp hy
  have hP := path_prepend (hPaths x hxC y hyD) hxz hyz.ne (notMem_empty _)
  rw [show 2*q-1+1=2*q by omega] at hP
  have hC := path_close hP hyz.symm
  exact hNC hC

theorem forbid_low_pair_distinct (hq : 2≤q) (hNC : ¬HasCycleLen (2*q+1) G)
    (h : StrongSides G C D (6*q+2)) {x y u v : V} (hxy : G.Adj x y)
    (hx : x∉C) (hy : y∉C) (hu : u∈C) (hv : v∈C) (hu' : G.Adj x u) (hv' : G.Adj y v) :
    u=v := by
  by_contra hne
  have hP := strong_even_path h hu hv hne (m:=q-1) (F:={x,y})
    (by omega) (by have h₂ : ({x,y} : Finset V).card≤2 := card_le_two; omega)
  have hxv : x≠v := fun he => hx (he.symm ▸ hv)
  have huy : u≠y := fun he => hy (he ▸ hu)
  have hvy : v≠y := fun he => hy (he ▸ hv)
  have hP₁ := path_prepend hP hu' hxv (show u∉({y} : Finset V) by simpa using huy)
  have hP₂ := path_append hP₁ hv'.symm hxy.ne (notMem_empty _)
  rw [show 2*(q-1)+1+1=2*q by omega] at hP₂
  have hC := path_close hP₂ hxy.symm
  exact hNC hC

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q : ℕ} {A B C D P Q : Finset V}
local notation "nV" => Fintype.card V
local notation "L" => lowVertices G A B
local notation "E" => aboveLow G A B

def IndependentPart (G : SimpleGraph V) (C : Finset V) := ∀ x∈C, ∀ y∈C, ¬G.Adj x y

theorem independent_insert {x : V} (h : IndependentPart G C)
    (hx : ∀ y∈C, ¬G.Adj x y) : IndependentPart G (insert x C) := by
  intro u hu v hv he
  by_cases hu' : u=x
  · subst u
    exact hx _ ((mem_insert.mp hv).resolve_left he.ne.symm) he
  by_cases hv' : v=x
  · subst v
    exact hx _ ((mem_insert.mp hu).resolve_left hu') he.symm
  exact h _ ((mem_insert.mp hu).resolve_left hu') _ ((mem_insert.mp hv).resolve_left hv') he

theorem color_of_partition (hC : IndependentPart G C) (hD : IndependentPart G D) (hEq : C ∪ D=univ) :
    G.Colorable 2 := by
  let c (x : V) : Fin 2 := if x∈C then 0 else 1
  refine ⟨Coloring.mk c ?_⟩
  intro x y he heq
  have hx (x : V) : x∈C ∨ x∈D := mem_union.mp (hEq.symm ▸ mem_univ x)
  unfold c at heq
  by_cases hx' : x∈C <;> by_cases hy' : y∈C
  · exact hC x hx' y hy' he
  · simp [hx',hy'] at heq
  · simp [hx',hy'] at heq
  exact hD _ ((hx x).resolve_left hx') _ ((hx y).resolve_left hy') he

theorem independent_of_empty_contacts {x : V} (h : IndependentPart G C)
    (hx : ¬ (localNeighbors G C x).Nonempty) : IndependentPart G (insert x C) :=
  independent_insert h (fun y hy he => hx ⟨y,mem_filter.mpr ⟨hy,he⟩⟩)

theorem high_low_cover (h : HighPartition G A B C D) : C ∪ D ∪ L=univ := by
  rw [h.union,aboveLow,sdiff_union_of_subset (subset_univ _)]

theorem color_one_low (h : HighPartition G A B C D) {x : V} (hL : L={x})
    (hNo : ¬((localNeighbors G C x).Nonempty ∧ (localNeighbors G D x).Nonempty)) :
    G.Colorable 2 := by
  have hEq := high_low_cover h
  rw [hL] at hEq
  by_cases hx : (localNeighbors G C x).Nonempty
  · refine color_of_partition h.no_left (independent_of_empty_contacts h.no_right (fun hy => hNo ⟨hx,hy⟩)) ?_
    ext z
    have hz : z ∈ C ∪ D ∪ ({x} : Finset V) := hEq.symm ▸ mem_univ z
    simp only [mem_union,mem_insert,mem_singleton,mem_univ,iff_true] at hz ⊢
    tauto
  refine color_of_partition (independent_of_empty_contacts h.no_left hx) h.no_right ?_
  ext z
  have hz : z ∈ C ∪ D ∪ ({x} : Finset V) := hEq.symm ▸ mem_univ z
  simp only [mem_union,mem_insert,mem_singleton,mem_univ,iff_true] at hz ⊢
  tauto

theorem low_pair_same_contacts (h : HighPartition G A B C D) {x y : V} (hL : L={x,y})
    (hnx : ¬((localNeighbors G C x).Nonempty ∧ (localNeighbors G D x).Nonempty))
    (hny : ¬((localNeighbors G C y).Nonempty ∧ (localNeighbors G D y).Nonempty))
    (hc : ¬G.Colorable 2) :
    G.Adj x y ∧
      (((localNeighbors G C x).Nonempty ∧ (localNeighbors G C y).Nonempty) ∨
       ((localNeighbors G D x).Nonempty ∧ (localNeighbors G D y).Nonempty)) := by
  classical
  have hEq := high_low_cover h
  rw [hL] at hEq
  have hxcyD (hx : ¬(localNeighbors G C x).Nonempty) (hy : ¬(localNeighbors G D y).Nonempty) : False := by
    apply hc
    refine color_of_partition (independent_of_empty_contacts h.no_left hx)
      (independent_of_empty_contacts h.no_right hy) ?_
    ext z
    have he : z ∈ C ∪ D ∪ ({x,y} : Finset V) := hEq.symm ▸ mem_univ z
    simp only [mem_union,mem_insert,mem_singleton] at he ⊢
    simp only [mem_univ,iff_true]
    tauto
  have hxdyC (hx : ¬(localNeighbors G D x).Nonempty) (hy : ¬(localNeighbors G C y).Nonempty) : False := by
    apply hc
    refine color_of_partition (independent_of_empty_contacts h.no_left hy)
      (independent_of_empty_contacts h.no_right hx) ?_
    ext z
    have he : z ∈ C ∪ D ∪ ({x,y} : Finset V) := hEq.symm ▸ mem_univ z
    simp only [mem_union,mem_insert,mem_singleton] at he ⊢
    simp only [mem_univ,iff_true]
    tauto
  have h₁ : (localNeighbors G C x).Nonempty ∨ (localNeighbors G D y).Nonempty := by tauto
  have h₂ : (localNeighbors G D x).Nonempty ∨ (localNeighbors G C y).Nonempty := by tauto
  have hSame :
      ((localNeighbors G C x).Nonempty ∧ (localNeighbors G C y).Nonempty) ∨
        ((localNeighbors G D x).Nonempty ∧ (localNeighbors G D y).Nonempty) := by tauto
  refine ⟨?_,hSame⟩
  by_contra hbad
  rcases hSame with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hD' := independent_of_empty_contacts h.no_right (fun hd => hnx ⟨hx,hd⟩)
    have hD'' : IndependentPart G (insert y (insert x D)) := by
      apply independent_insert hD'
      intro z hz he
      rcases mem_insert.mp hz with rfl|hz
      · exact hbad he.symm
      exact hny ⟨hy,⟨z,mem_filter.mpr ⟨hz,he⟩⟩⟩
    apply hc
    refine color_of_partition h.no_left hD'' ?_
    ext z
    have he : z ∈ C ∪ D ∪ ({x,y} : Finset V) := hEq.symm ▸ mem_univ z
    simp only [mem_union,mem_insert,mem_singleton] at he ⊢
    simp only [mem_univ,iff_true]
    tauto
  have hC' := independent_of_empty_contacts h.no_left (fun hd => hnx ⟨hd,hx⟩)
  have hC'' : IndependentPart G (insert y (insert x C)) := by
    apply independent_insert hC'
    intro z hz he
    rcases mem_insert.mp hz with rfl|hz
    · exact hbad he.symm
    exact hny ⟨⟨z,mem_filter.mpr ⟨hz,he⟩⟩,hy⟩
  apply hc
  refine color_of_partition hC'' h.no_right ?_
  ext z
  have he : z ∈ C ∪ D ∪ ({x,y} : Finset V) := hEq.symm ▸ mem_univ z
  simp only [mem_union,mem_insert,mem_singleton] at he ⊢
  simp only [mem_univ,iff_true]
  tauto

theorem low_pair_fee (hq : 2≤q) (hNC : ¬HasCycleLen (2*q+1) G) {x y : V}
    (hL : L={x,y}) (hPQ : P ∪ Q=E) (hStrong : StrongSides G P Q (6*q+2))
    (he : G.Adj x y) (hx : (localNeighbors G P x).Nonempty) (hy : (localNeighbors G P y).Nonempty)
    (hx' : ¬(localNeighbors G Q x).Nonempty) (hy' : ¬(localNeighbors G Q y).Nonempty) :
    G.edgeFinset.card ≤ (internalEdges G E).card+3 := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨huP,huE⟩ := mem_filter.mp hu
  obtain ⟨hvP,hvE⟩ := mem_filter.mp hv
  have hxL : x∈L := by simp [hL]
  have hyL : y∈L := by simp [hL]
  have hxP : x∉P := fun h => (mem_sdiff.mp (hPQ ▸ mem_union_left Q h)).2 hxL
  have hyP : y∉P := fun h => (mem_sdiff.mp (hPQ ▸ mem_union_left Q h)).2 hyL
  have hUV := forbid_low_pair_distinct hq hNC hStrong he hxP hyP huP hvP huE hvE
  subst v
  have hdx : G.degree x≤2 := by
    have hSub : G.neighborFinset x ⊆ {y,u} := by
      intro z hz
      have hAdj := (G.mem_neighborFinset x z).mp hz
      by_cases hLz : z∈L
      · rw [hL] at hLz
        rcases mem_insert.mp hLz with rfl|hz
        · exact (G.loopless _ hAdj).elim
        simp only [mem_singleton] at hz
        simp [hz]
      have hE : z∈E := mem_sdiff.mpr ⟨mem_univ _,hLz⟩
      rw [← hPQ] at hE
      rcases mem_union.mp hE with hzP|hzQ
      · have heq := forbid_low_pair_distinct hq hNC hStrong he hxP hyP hzP huP hAdj hvE
        simp [heq]
      exact (hx' ⟨z,mem_filter.mpr ⟨hzQ,hAdj⟩⟩).elim
    exact (card_le_card hSub).trans card_le_two
  have hdy : G.degree y≤2 := by
    have hSub : G.neighborFinset y ⊆ {x,u} := by
      intro z hz
      have hAdj := (G.mem_neighborFinset y z).mp hz
      by_cases hLz : z∈L
      · rw [hL] at hLz
        rcases mem_insert.mp hLz with rfl|hz
        · simp
        rw [mem_singleton.mp hz] at hAdj
        exact (G.loopless _ hAdj).elim
      have hE : z∈E := mem_sdiff.mpr ⟨mem_univ _,hLz⟩
      rw [← hPQ] at hE
      rcases mem_union.mp hE with hzP|hzQ
      · have heq := forbid_low_pair_distinct hq hNC hStrong he.symm hyP hxP hzP huP hAdj huE
        simp [heq]
      exact (hy' ⟨z,mem_filter.mpr ⟨hzQ,hAdj⟩⟩).elim
    exact (card_le_card hSub).trans card_le_two
  have hEq : (univ : Finset V) \ E=L := by ext; simp [aboveLow]
  have hSum := across_compl_degree G E
  rw [hEq,hL,sum_pair he.ne,← hL] at hSum
  have hEdge := edge_split_set G E
  change G.edgeFinset.card = (G.induce ((univ \ E : Finset V) : Set V)).edgeFinset.card +
    (G.induce (E : Set V)).edgeFinset.card+across G (univ \ E) E at hEdge
  rw [← internal_card,← internal_card,hEq] at hEdge
  have hInt : 0<(internalEdges G L).card :=
    card_pos.mpr ⟨s(x,y),mem_inter.mpr ⟨mem_edgeFinset.mpr he,mk_mem_sym2_iff.mpr ⟨hxL,hyL⟩⟩⟩
  omega

theorem odd_upper (hq : 2≤q) (hn : 318*q≤nV) (hNC : ¬HasCycleLen (2*q+1) G) (hNCol : ¬G.Colorable 2) :
    G.edgeFinset.card≤(nV-2)^2/4+3 := by
  rw [← turan_two_floor]
  by_contra! he
  obtain ⟨A,B,cut⟩ := find_odd_cut hq hn hNC he.le
  obtain ⟨C,D,partition⟩ := high_partition hq hNC cut.strong
  let S := lowVertices G A B
  have hFew := at_most_two_low cut partition he.le
  change S.card≤2 at hFew
  rcases show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega with hS|hS|hS
  · have h := high_low_cover partition
    rw [show lowVertices G A B=∅ from card_eq_zero.mp hS,union_empty] at h
    exact hNCol (color_of_partition partition.no_left partition.no_right h)
  · obtain ⟨z,hL⟩ := card_eq_one.mp hS
    have hz : z∈S := by rw [hL]; simp
    have hPaths (x : V) (hx : x∈C) (y : V) (hy : y∈D) : InteriorPath G x y (2*q-1) {z} :=
      one_low_opposite_path hq cut partition he.le hS hx hy hz
    have hNo := forbid_low_both_contacts hq hNC z hPaths
    exact hNCol (color_one_low partition hL hNo)
  obtain ⟨x,y,hxy,hL⟩ := card_eq_two.mp hS
  have hStrong := strong_high_two_low hq hn cut partition he.le hS
  have hNo (z : V) (hz : z∈S) : ¬((localNeighbors G C z).Nonempty ∧ (localNeighbors G D z).Nonempty) := by
    apply forbid_low_both_contacts hq hNC z
    intro x hx y hy
    have h := strong_odd_path hStrong hx hy (m:=q-1) (F:={z}) (by omega) (by rw [card_singleton]; omega)
    rwa [show 2*(q-1)+1=2*q-1 by omega] at h
  have hNx := hNo x (by simp [hL])
  have hNy := hNo y (by simp [hL])
  obtain ⟨hAdj,hBoth⟩ := low_pair_same_contacts partition hL hNx hNy hNCol
  have hPrice : G.edgeFinset.card ≤ (internalEdges G (aboveLow G A B)).card+3 := by
    rcases hBoth with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact low_pair_fee hq hNC hL partition.union hStrong hAdj hx hy
        (fun he => hNx ⟨hx,he⟩) (fun he => hNy ⟨hy,he⟩)
    have hUnion : D ∪ C=aboveLow G A B := (union_comm _ _).trans partition.union
    exact low_pair_fee hq hNC hL hUnion hStrong.swap hAdj hx hy
      (fun he => hNx ⟨he,hx⟩) (fun he => hNy ⟨he,hy⟩)
  rw [high_edge_count partition] at hPrice
  have hProd := balanced_product_cap (high_size partition)
  change C.card*D.card≤edgesTuran (nV-S.card) 2 at hProd
  rw [hS] at hProd
  have hCap := across_le_product G C D
  omega

end Paper37Graphs
end


section
open Finset SimpleGraph
namespace Paper37Graphs
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {q n : ℕ}

theorem odd_cycle (hq : 2≤q) (hn : 318*q≤n) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=n → ¬HasCycleLen (2*q+1) G → ¬G.Colorable 2 →
      G.edgeFinset.card ≤ (n-2)^2/4+3) ∧
    ∃ (G : SimpleGraph (Option (Option (Fin (n-2))))) (_ : DecidableRel G.Adj),
      ¬HasCycleLen (2*q+1) G ∧ ¬G.Colorable 2 ∧ G.edgeFinset.card=(n-2)^2/4+3 := by
  refine ⟨?_,odd_lower hq (by omega)⟩
  intro V _ _ G _ hV hNC hc
  have h := odd_upper hq (by rwa [hV]) hNC hc
  rwa [hV] at h

end Paper37Graphs
end

#check Paper37Graphs.turan_unique
#check Paper37Graphs.brouwer
#check Paper37Graphs.brouwer_upper
#check Paper37Graphs.brouwer_lower
#check Paper37Graphs.book_large_clique
#check Paper37Graphs.book_two
#check Paper37Graphs.odd_lower
#check Paper37Graphs.odd_upper
#check Paper37Graphs.odd_cycle

#print axioms Paper37Graphs.turan_unique
#print axioms Paper37Graphs.turan_increment
#print axioms Paper37Graphs.min_degree_bound
#print axioms Paper37Graphs.turan_colorable
#print axioms Paper37Graphs.loss_two_k
#print axioms Paper37Graphs.induction_reduction
#print axioms Paper37Graphs.in_slots
#print axioms Paper37Graphs.in_singles
#print axioms Paper37Graphs.slots_nonempty
#print axioms Paper37Graphs.singleton_unique
#print axioms Paper37Graphs.singles_clique
#print axioms Paper37Graphs.eligible_nonempty
#print axioms Paper37Graphs.representatives_large
#print axioms Paper37Graphs.representatives_small
#print axioms Paper37Graphs.tuple_has_gap
#print axioms Paper37Graphs.ticket_minimum
#print axioms Paper37Graphs.fixed_coordinates
#print axioms Paper37Graphs.ticket_cost
#print axioms Paper37Graphs.completeColors_adj
#print axioms Paper37Graphs.completeColors_free
#print axioms Paper37Graphs.filledAround_mono
#print axioms Paper37Graphs.filledAround_degree
#print axioms Paper37Graphs.completeColors_degree
#print axioms Paper37Graphs.extendColor_card
#print axioms Paper37Graphs.split_at
#print axioms Paper37Graphs.edgeCard_congr
#print axioms Paper37Graphs.edgeCard_natCard
#print axioms Paper37Graphs.complete_margin
#print axioms Paper37Graphs.ticketEdge_inj
#print axioms Paper37Graphs.gap_count
#print axioms Paper37Graphs.allSlots_total
#print axioms Paper37Graphs.donor
#print axioms Paper37Graphs.move_increase
#print axioms Paper37Graphs.complete_deficit
#print axioms Paper37Graphs.extending_other_card
#print axioms Paper37Graphs.critical_bound
#print axioms Paper37Graphs.brouwer_upper
#print axioms Paper37Graphs.Switch.a_ne_b
#print axioms Paper37Graphs.Switch.dropped_edges
#print axioms Paper37Graphs.Switch.adj_graph
#print axioms Paper37Graphs.Switch.drop_sub
#print axioms Paper37Graphs.Switch.dropped_count
#print axioms Paper37Graphs.Switch.edge_count
#print axioms Paper37Graphs.Switch.free
#print axioms Paper37Graphs.Switch.pentagon_edges
#print axioms Paper37Graphs.Switch.outside_pentagon
#print axioms Paper37Graphs.Switch.outside_adj
#print axioms Paper37Graphs.Switch.noncolor
#print axioms Paper37Graphs.residue_capacity
#print axioms Paper37Graphs.brouwer_lower
#print axioms Paper37Graphs.noncolor_edge
#print axioms Paper37Graphs.brouwer
#print axioms Paper37Graphs.bookfree_of_cliquefree
#print axioms Paper37Graphs.bookfree_induce
#print axioms Paper37Graphs.finsetCardOnSet
#print axioms Paper37Graphs.rest_card
#print axioms Paper37Graphs.edge_split_set
#print axioms Paper37Graphs.clique_book_bound
#print axioms Paper37Graphs.grouped_increment
#print axioms Paper37Graphs.book_uniform_bound
#print axioms Paper37Graphs.book_clique_penalty
#print axioms Paper37Graphs.book_ordinary
#print axioms Paper37Graphs.book_upper_large_clique
#print axioms Paper37Graphs.book_lower_large_clique
#print axioms Paper37Graphs.turan_two_prod
#print axioms Paper37Graphs.turan_two_floor
#print axioms Paper37Graphs.turan_two_drop
#print axioms Paper37Graphs.triangle_bipartite_rest
#print axioms Paper37Graphs.side_counts
#print axioms Paper37Graphs.binary_capacity
#print axioms Paper37Graphs.pair_contacts
#print axioms Paper37Graphs.triangle_contacts
#print axioms Paper37Graphs.clique_cap
#print axioms Paper37Graphs.triangle_pair_outside
#print axioms Paper37Graphs.triangle_used
#print axioms Paper37Graphs.triangle_finish
#print axioms Paper37Graphs.book_color_gap
#print axioms Paper37Graphs.book_side_coverage
#print axioms Paper37Graphs.dense_side_vertices
#print axioms Paper37Graphs.book_upper_two
#print axioms Paper37Graphs.addHub_size
#print axioms Paper37Graphs.triangle_noncolor
#print axioms Paper37Graphs.addHub_bookFree
#print axioms Paper37Graphs.residue_at_least
#print axioms Paper37Graphs.book_lower_two
#print axioms Paper37Graphs.book_large_clique
#print axioms Paper37Graphs.book_two
#print axioms Paper37Graphs.odd_cannot_alternate
#print axioms Paper37Graphs.triangleAttachment_size
#print axioms Paper37Graphs.triangleAttachment_noncolor
#print axioms Paper37Graphs.triangleAttachment_odd_free
#print axioms Paper37Graphs.odd_lower
#print axioms Paper37Graphs.find_outside
#print axioms Paper37Graphs.path_prepend
#print axioms Paper37Graphs.path_reverse
#print axioms Paper37Graphs.path_append
#print axioms Paper37Graphs.cycle_from_order
#print axioms Paper37Graphs.path_close
#print axioms Paper37Graphs.path_avoid_mono
#print axioms Paper37Graphs.StrongSides.swap
#print axioms Paper37Graphs.strong_even_path
#print axioms Paper37Graphs.strong_odd_path
#print axioms Paper37Graphs.high_degree_chain
#print axioms Paper37Graphs.internal_card
#print axioms Paper37Graphs.internal_erase
#print axioms Paper37Graphs.neighbor_chain_closes
#print axioms Paper37Graphs.local_path_free_cap
#print axioms Paper37Graphs.across_comm
#print axioms Paper37Graphs.sum_internal_degrees
#print axioms Paper37Graphs.across_compl_degree
#print axioms Paper37Graphs.across_le_product
#print axioms Paper37Graphs.across_missing
#print axioms Paper37Graphs.heavy_sizes
#print axioms Paper37Graphs.balanced_product_cap
#print axioms Paper37Graphs.missedIn_mono
#print axioms Paper37Graphs.reliable_cut
#print axioms Paper37Graphs.find_odd_cut
#print axioms Paper37Graphs.strong_neighbors
#print axioms Paper37Graphs.odd_no_same_side_edge
#print axioms Paper37Graphs.strong_side_independent
#print axioms Paper37Graphs.no_contact_both
#print axioms Paper37Graphs.low_outside
#print axioms Paper37Graphs.high_partition
#print axioms Paper37Graphs.low_degree_bound
#print axioms Paper37Graphs.across_pairs
#print axioms Paper37Graphs.across_nonedge_pairs
#print axioms Paper37Graphs.high_edge_count
#print axioms Paper37Graphs.high_size
#print axioms Paper37Graphs.low_remove_budget
#print axioms Paper37Graphs.at_most_two_low
#print axioms Paper37Graphs.missed_one_low
#print axioms Paper37Graphs.missed_two_low
#print axioms Paper37Graphs.pair_common_from_cut
#print axioms Paper37Graphs.strong_high_two_low
#print axioms Paper37Graphs.opposite_missing_sum
#print axioms Paper37Graphs.take_neighbor_avoiding
#print axioms Paper37Graphs.one_low_opposite_path
#print axioms Paper37Graphs.forbid_low_both_contacts
#print axioms Paper37Graphs.forbid_low_pair_distinct
#print axioms Paper37Graphs.independent_insert
#print axioms Paper37Graphs.color_of_partition
#print axioms Paper37Graphs.independent_of_empty_contacts
#print axioms Paper37Graphs.high_low_cover
#print axioms Paper37Graphs.color_one_low
#print axioms Paper37Graphs.low_pair_same_contacts
#print axioms Paper37Graphs.low_pair_fee
#print axioms Paper37Graphs.odd_upper
#print axioms Paper37Graphs.odd_cycle
