import Paper37A
import Mathlib.Data.Fintype.Perm


section
open Finset Turan Faces
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {S : Finset α} {T U : Finset β} {r : ℕ}

def splitFinset (T : Finset β) : T ⊕ ↥((univ : Finset β) \ T) ≃ β :=
  (Equiv.sumCongr (Equiv.refl T) (Equiv.subtypeEquivRight (by simp))).trans
    (Equiv.sumCompl (fun x => x ∈ T))

theorem splitFinset_left (T : Finset β) (x : T) : splitFinset T (.inl x)=x.val := rfl

theorem maps_finset (h : T.card=U.card) : ∃ p : Equiv.Perm β, T.map p.toEmbedding=U := by
  have hh : (univ \ T).card=(univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),h]
  let A := T.equivOfCardEq h
  let B := (univ \ T).equivOfCardEq hh
  let p := (splitFinset T).symm.trans ((Equiv.sumCongr A B).trans (splitFinset U))
  have hp (x : T) : p x.val=(A x).val := by
    have he : (splitFinset T).symm x.val=Sum.inl x := by
      rw [← splitFinset_left T x,Equiv.symm_apply_apply]
    simp only [p,Equiv.trans_apply,he]
    rfl
  refine ⟨p,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change p x ∈ U
  exact hp ⟨x,hx⟩ ▸ (A ⟨x,hx⟩).property

theorem fibers_same (S : Finset α) (h : T.card=U.card) :
    ((univ : Finset (α ≃ β)).filter (fun p => S.map p.toEmbedding=T)).card =
      ((univ : Finset (α ≃ β)).filter (fun p => S.map p.toEmbedding=U)).card := by
  obtain ⟨e,he⟩ := maps_finset h
  have he' : U.map e.symm.toEmbedding=T := by rw [← he,map_map]; simp
  refine card_bij' (fun p _ => p.trans e) (fun p _ => p.trans e.symm) ?_ ?_ ?_ ?_
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change S.map (p.toEmbedding.trans e.toEmbedding)=U
    rw [← map_map,(mem_filter.mp hp).2,he]
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change S.map (p.toEmbedding.trans e.symm.toEmbedding)=T
    rw [← map_map,(mem_filter.mp hp).2,he']
  · intros
    ext x
    simp
  intros
  ext x
  simp

theorem assignment_count (s : α ≃ β) (S : Finset α) (B : Graph β)
    (hB : Uniform B S.card) :
    ((univ : Finset (α ≃ β)).filter (fun p => S.map p.toEmbedding ∈ B)).card*
      (Fintype.card β).choose S.card = B.card * Fintype.card (α ≃ β) := by
  classical
  let f (p : α ≃ β) := S.map p.toEmbedding
  let w := ((univ : Finset (α ≃ β)).filter (fun p => f p=f s)).card
  have hw (T : Finset β) (hT : T.card=S.card) :
      ((univ : Finset (α ≃ β)).filter (fun p => f p=T)).card=w := by
    unfold w
    exact fibers_same S (hT.trans (card_map _).symm)
  have hh := card_eq_sum_card_fiberwise (s:=univ) (t:=univ.powersetCard S.card) (f:=f)
    (fun p _ => mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩)
  rw [sum_congr rfl (fun T hT => hw T (mem_powersetCard.mp hT).2),sum_const,smul_eq_mul,
    card_powersetCard,card_univ,card_univ] at hh
  let R := (univ : Finset (α ≃ β)).filter (fun p => f p ∈ B)
  have hh' := card_eq_sum_card_fiberwise (s:=R) (t:=B) (f:=f) (fun p hp => (mem_filter.mp hp).2)
  have he (T : Finset β) (hT : T ∈ B) :
      (R.filter (fun p => f p=T)).card=w := by
    rw [show R.filter (fun p => f p=T)=((univ : Finset (α ≃ β)).filter (fun p => f p=T)) by
      ext p
      simp only [R,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
      exact fun ht => ht.symm ▸ hT]
    exact hw T (hB T hT)
  rw [sum_congr rfl he,sum_const,smul_eq_mul] at hh'
  change R.card*(Fintype.card β).choose S.card = B.card*Fintype.card (α ≃ β)
  rw [hh,hh']
  ring

theorem avoid_two_families (s : α ≃ β) (A C : Graph α) (B D : Graph β)
    (hA : Uniform A r) (hC : Uniform C r) (hB : Uniform B r) (hD : Uniform D r)
    (h : A.card*B.card+C.card*D.card < (Fintype.card β).choose r) :
    ∃ p : α ≃ β, (∀ S ∈ A, S.map p.toEmbedding ∉ B) ∧ (∀ T ∈ C, T.map p.toEmbedding ∉ D) := by
  classical
  by_contra! hn
  let bad (B : Graph β) (S : Finset α) :=
    (univ : Finset (α ≃ β)).filter (fun p => S.map p.toEmbedding ∈ B)
  have cover : (univ : Finset (α ≃ β)) ⊆ A.biUnion (bad B) ∪ C.biUnion (bad D) := by
    intro p hp
    by_cases h : ∀ S ∈ A, S.map p.toEmbedding ∉ B
    · obtain ⟨T,hT,hh⟩ := hn p h
      exact mem_union_right _ (mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨hp,hh⟩⟩)
    push Not at h
    obtain ⟨T,hT,hh⟩ := h
    exact mem_union_left _ (mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨hp,hh⟩⟩)
  have hc := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  rw [card_univ] at hc
  let m := (Fintype.card β).choose r
  have hu (A : Graph α) (B : Graph β) (ha : Uniform A r) (hb : Uniform B r) :
      (∑ S ∈ A, (bad B S).card)*m = A.card*B.card*Fintype.card (α ≃ β) := by
    rw [sum_mul]
    have hg (S) (hS : S ∈ A) : (bad B S).card*m=B.card*Fintype.card (α ≃ β) := by
      unfold m
      rw [← ha S hS]
      exact assignment_count s S B (by rw [ha S hS]; exact hb)
    rw [sum_congr rfl hg,sum_const,smul_eq_mul]
    ring
  have hc' := Nat.mul_le_mul_right m hc
  rw [add_mul,hu A B hA hB,hu C D hC hD] at hc'
  have hp : 0 < Fintype.card (α ≃ β) := Fintype.card_pos_iff.mpr ⟨s⟩
  linarith only [hc',Nat.mul_lt_mul_of_pos_right h hp]

theorem two_link_charge (s : α ≃ β) (A C : Graph α) (B D : Graph β) (c : ℕ)
    (hA : Uniform A r) (hC : Uniform C r) (hB : Uniform B r) (hD : Uniform D r)
    (h₁ : c*A.card ≤ (Fintype.card β).choose r)
    (h₂ : c*C.card ≤ (Fintype.card β).choose r)
    (hp : 0 < (Fintype.card β).choose r)
    (hn : ∀ p : α ≃ β, (∃ S ∈ A, S.map p.toEmbedding ∈ B) ∨
      (∃ T ∈ C, T.map p.toEmbedding ∈ D)) :
    c ≤ B.card+D.card := by
  by_contra! h
  have hh := Nat.mul_lt_mul_of_pos_right h hp
  have ha := Nat.mul_le_mul_right B.card h₁
  have hb := Nat.mul_le_mul_right D.card h₂
  have hs : A.card*B.card+C.card*D.card < (Fintype.card β).choose r := by
    by_contra! hs
    linarith only [ha,hb,hh,Nat.mul_le_mul_left c hs]
  obtain ⟨p,hp₁,hp₂⟩ := avoid_two_families s A C B D hA hC hB hD hs
  rcases hn p with ⟨E,hE,h⟩|⟨E,hE,h⟩
  · exact hp₁ E hE h
  exact hp₂ E hE h

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {S E : Finset V} {x y : V} {a b : W}
variable {k r : ℕ}

def other (a b : W) : Finset W := univ \ {a,b}

theorem other_mem {z : W} : z ∈ other a b ↔ z ≠ a ∧ z ≠ b := by
  simp [other,not_or]

def pin (p : ↥(other a b) ≃ S) (x y : V) (z : W) : V :=
  if h : z ∈ other a b then (p ⟨z,h⟩).val else if z=a then x else y

theorem pin_a (p : ↥(other a b) ≃ S) (x y : V) : pin p x y a=x := by simp [pin,other_mem]
theorem pin_b (p : ↥(other a b) ≃ S) (hne : a ≠ b) (x y : V) : pin p x y b=y := by
  simp [pin,other_mem,hne.symm]
theorem pin_rest (p : ↥(other a b) ≃ S) (x y : V) {z : W} (hz : z ∈ other a b) :
    pin p x y z=(p ⟨z,hz⟩).val := by rw [pin,dif_pos hz]

theorem pin_injective (p : ↥(other a b) ≃ S) (hn : a ≠ b) (he : x ≠ y)
    (hx : x ∉ S) (hy : y ∉ S) : Function.Injective (pin p x y) := by
  intro i j hij
  by_cases hi : i ∈ other a b
  · by_cases hj : j ∈ other a b
    · rw [pin_rest p x y hi,pin_rest p x y hj] at hij
      exact congrArg Subtype.val (p.injective (Subtype.ext hij))
    rw [pin_rest p x y hi] at hij
    rcases (by simpa only [other_mem,not_and_or,not_not] using hj : j=a ∨ j=b) with rfl|rfl
    · rw [pin_a] at hij
      exact (hx (hij ▸ (p ⟨i,hi⟩).property)).elim
    rw [pin_b p hn] at hij
    exact (hy (hij ▸ (p ⟨i,hi⟩).property)).elim
  by_cases hj : j ∈ other a b
  · rw [pin_rest p x y hj] at hij
    rcases (by simpa only [other_mem,not_and_or,not_not] using hi : i=a ∨ i=b) with rfl|rfl
    · rw [pin_a] at hij
      exact (hx (hij.symm ▸ (p ⟨j,hj⟩).property)).elim
    rw [pin_b p hn] at hij
    exact (hy (hij.symm ▸ (p ⟨j,hj⟩).property)).elim
  have hi' : i=a ∨ i=b := by simpa only [other_mem,not_and_or,not_not] using hi
  have hj' : j=a ∨ j=b := by simpa only [other_mem,not_and_or,not_not] using hj
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl
  · rfl
  · rw [pin_a,pin_b p hn] at hij
    exact (he hij).elim
  · rw [pin_a,pin_b p hn] at hij
    exact (he hij.symm).elim
  rfl

def pinEmbedding (p : ↥(other a b) ≃ S) (hn : a ≠ b) (he : x ≠ y)
    (hx : x ∉ S) (hy : y ∉ S) : W ↪ V := ⟨pin p x y,pin_injective p hn he hx hy⟩

theorem pin_map {p : ↥(other a b) ≃ S} {g : W ↪ V} {T : Finset W}
    (hg : (g : W → V)=pin p x y) (ht : T ⊆ other a b) :
    T.map g = ((T.subtype (· ∈ other a b)).map p.toEmbedding).map (Function.Embedding.subtype (· ∈ S)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    refine mem_map.mpr ⟨p ⟨w,ht hw⟩,mem_map_of_mem _ (mem_subtype.mpr hw),?_⟩
    change (p ⟨w,ht hw⟩).val=g w
    rw [hg,pin_rest]
  intro hz
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
  refine mem_map.mpr ⟨u.val,mem_subtype.mp hu,?_⟩
  change g u.val=(p u).val
  rw [hg,pin_rest]

def links (J : Graph W) (a : W) (X : Finset W) : Graph X :=
  (J.filter (a ∈ ·)).image (fun T => (T.erase a).subtype (· ∈ X))

theorem links_size {u : W} (X : Finset W) (ht : ∀ T ∈ J, u ∈ T → T.erase u ⊆ X) :
    (links J u X).card=deg J {u} := by
  unfold links deg
  have heq : Set.InjOn (fun T : Finset W => (T.erase u).subtype (· ∈ X))
      ↑(J.filter (u ∈ ·)) := by
    intro E he F hf h
    obtain ⟨he,hu⟩ := mem_filter.mp he
    obtain ⟨hf,hv⟩ := mem_filter.mp hf
    have hi := congrArg (·.map (Function.Embedding.subtype (· ∈ X))) h
    dsimp only at hi
    rw [subtype_map_of_mem (ht _ he hu),subtype_map_of_mem (ht _ hf hv)] at hi
    rw [← insert_erase hu,← insert_erase hv,hi]
  rw [card_image_of_injOn heq,show J.filter (u ∈ ·)=J.filter ({u} ⊆ ·) by
    ext T; simp only [mem_filter,singleton_subset_iff]]

theorem links_uniform {u : W} (X : Finset W) (hu : Uniform J r)
    (ht : ∀ T ∈ J, u ∈ T → T.erase u ⊆ X) : Uniform (links J u X) (r-1) := by
  intro E he
  obtain ⟨T,hT,rfl⟩ := mem_image.mp he
  obtain ⟨ht',hh⟩ := mem_filter.mp hT
  have h := congrArg Finset.card (subtype_map_of_mem (ht T ht' hh))
  rw [card_map,card_erase_of_mem hh,hu _ ht'] at h
  exact h

def missingLinks (H : Graph V) (S : Finset V) (x : V) (r : ℕ) : Graph S :=
  (allSets ↥S (r-1)).filter (fun T => insert x (T.map (Function.Embedding.subtype (· ∈ S))) ∉ H)

theorem panel_core_charge
    (hu : Uniform H r) (hJ : Uniform J r) (hr : 3 ≤ r) (hk : r ≤ k)
    (hW : Fintype.card W=k+1) (hS : S.card=k-1) (hne : a ≠ b)
    (hJab : ∀ T ∈ J, ¬ ({a,b} : Finset W) ⊆ T)
    (hH : ¬ copy J H) (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y)
    (hDis : Disjoint S E)
    (hOld : S.powersetCard r ⊆ H) (hRich : PairwiseRich H k r S)
    (hX : ∀ z ∈ S, rich H k r {x,z}) (hY : ∀ z ∈ S, rich H k r {y,z})
    (ha : (k-2).choose (r-2)*deg J {a} ≤ (k-1).choose (r-1))
    (hb : (k-2).choose (r-2)*deg J {b} ≤ (k-1).choose (r-1)) :
    (k-2).choose (r-2) ≤ (missingLinks H S x r).card+(missingLinks H S y r).card := by
  have hnX : x ∉ S := fun h => disjoint_left.mp hDis h hx
  have hnY : y ∉ S := fun h => disjoint_left.mp hDis h hy
  have ho : (other a b).card=S.card := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,card_pair hne,hW,hS]
    omega
  let e := (other a b).equivOfCardEq ho
  have hA (T) (hT : T ∈ J) (haT : a ∈ T) : T.erase a ⊆ other a b := by
    intro z hz
    obtain ⟨ha,hz⟩ := mem_erase.mp hz
    exact other_mem.mpr ⟨ha,fun he => hJab T hT (insert_subset haT (singleton_subset_iff.mpr (he ▸ hz)))⟩
  have hB (T) (hT : T ∈ J) (hbT : b ∈ T) : T.erase b ⊆ other a b := by
    intro z hz
    obtain ⟨hb,hz⟩ := mem_erase.mp hz
    exact other_mem.mpr ⟨fun he => hJab T hT (insert_subset (he ▸ hz) (singleton_subset_iff.mpr hbT)),hb⟩
  have hp : Fintype.card ↥S=k-1 := (Fintype.card_coe S).trans hS
  have hp' : 0 < (Fintype.card ↥S).choose (r-1) := by rw [hp]; exact Nat.choose_pos (by omega)
  have ha' : (k-2).choose (r-2)*(links J a (other a b)).card ≤ (Fintype.card ↥S).choose (r-1) := by rw [links_size _ hA,hp]; exact ha
  have hb' : (k-2).choose (r-2)*(links J b (other a b)).card ≤ (Fintype.card ↥S).choose (r-1) := by rw [links_size _ hB,hp]; exact hb
  apply two_link_charge e (links J a (other a b)) (links J b (other a b))
    (missingLinks H S x r) (missingLinks H S y r) _ (links_uniform _ hJ hA) (links_uniform _ hJ hB)
    (fun _ h => all_mem.mp (mem_filter.mp h).1) (fun _ h => all_mem.mp (mem_filter.mp h).1) ha' hb' hp'
  intro p
  by_contra! hm
  have hm₁ (T) (hT : T ∈ links J a (other a b)) :
      insert x ((T.map p.toEmbedding).map (Function.Embedding.subtype (· ∈ S))) ∈ H := by
    by_contra! hn
    exact hm.1 _ hT (mem_filter.mpr ⟨all_mem.mpr (by rw [card_map]; exact links_uniform _ hJ hA T hT),hn⟩)
  have hm₂ (T) (hT : T ∈ links J b (other a b)) :
      insert y ((T.map p.toEmbedding).map (Function.Embedding.subtype (· ∈ S))) ∈ H := by
    by_contra! hn
    exact hm.2 _ hT (mem_filter.mpr ⟨all_mem.mpr (by rw [card_map]; exact links_uniform _ hJ hB T hT),hn⟩)
  let g := pinEmbedding p hne hxy hnX hnY
  have ga : g a=x := pin_a p x y
  have gb : g b=y := pin_b p hne x y
  have gr (z : W) (hz : z ∈ other a b) : g z ∈ S := by
    change pin p x y z ∈ S
    rw [pin_rest p x y hz]
    exact (p ⟨z,hz⟩).property
  have hMaps (T : Finset W) (hT : T ⊆ other a b) : T.map g ⊆ S := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    exact gr _ (hT hw)
  have hall (T) (hT : T ∈ J) : T.map g ∈ H := by
    by_cases ht : a ∈ T
    · have he := hm₁ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hT,ht⟩))
      rwa [← pin_map (g:=g) rfl (hA _ hT ht),← ga,← map_insert,insert_erase ht] at he
    by_cases hbT : b ∈ T
    · have he := hm₂ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hT,hbT⟩))
      rwa [← pin_map (g:=g) rfl (hB _ hT hbT),← gb,← map_insert,insert_erase hbT] at he
    exact hOld (mem_powersetCard.mpr ⟨hMaps _ (fun z hz => other_mem.mpr
      ⟨fun e => ht (e ▸ hz),fun e => hbT (e ▸ hz)⟩),by rw [card_map,hJ _ hT]⟩)
  have heq : E ∩ Ground g=({a,b} : Finset W).map g := by
    refine Subset.antisymm ?_ (subset_inter ?_ (map_subset_map.mpr (subset_univ _)))
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_inter.mp hz
      obtain ⟨u,_,rfl⟩ := mem_map.mp hb
      by_cases ha' : u=a
      · subst u
        exact mem_map_of_mem _ (mem_insert_self _ _)
      by_cases hb' : u=b
      · subst u
        exact mem_map_of_mem _ (mem_insert_of_mem (mem_singleton_self _))
      exact (disjoint_left.mp hDis (gr _ (other_mem.mpr ⟨ha',hb'⟩)) ha).elim
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    rcases mem_insert.mp hu with rfl|hu
    · rwa [ga]
    rw [mem_singleton.mp hu,gb]
    exact hy
  apply hH
  refine copy_from_one hu hr hW hall (P:={a,b})
    (mem_filter.mpr ⟨all_mem.mpr (card_pair hne),hJab⟩) he heq ?_
  intro Q hQ hneQ
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (all_mem.mp (mem_filter.mp hQ).1)
  have pair (i j : W) : ({i,j} : Finset W).map g = {g i,g j} := by simp
  rw [pair]
  by_cases hi : i ∈ other a b
  · by_cases hj : j ∈ other a b
    · exact hRich _ (gr _ hi) _ (gr _ hj) (fun h => hij (g.injective h))
    have hj' : j=a ∨ j=b := by simpa only [other_mem,not_and_or,not_not] using hj
    rcases hj' with rfl|rfl
    · rw [ga,Finset.pair_comm]
      exact hX _ (gr _ hi)
    rw [gb,Finset.pair_comm]
    exact hY _ (gr _ hi)
  have hi' : i=a ∨ i=b := by simpa only [other_mem,not_and_or,not_not] using hi
  by_cases hj : j ∈ other a b
  · rcases hi' with rfl|rfl
    · rw [ga]
      exact hX _ (gr _ hj)
    rw [gb]
    exact hY _ (gr _ hj)
  have hj' : j=a ∨ j=b := by simpa only [other_mem,not_and_or,not_not] using hj
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl
  · contradiction
  · contradiction
  · exact (hneQ (by rw [Finset.pair_comm])).elim
  contradiction

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {S E R : Finset V} {x y : V} {a b : W}
variable {k t : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

structure CorePair (J : Graph W) (k t : ℕ) (a b : W) : Prop where
  uniform : Uniform J (t+2)
  card_ground : Fintype.card W=k+1
  distinct : a ≠ b
  separate : ∀ T ∈ J, ¬ ({a,b} : Finset W) ⊆ T
  left_charge : rate k t*deg J {a} ≤ (k-1).choose (t+1)
  right_charge : rate k t*deg J {b} ≤ (k-1).choose (t+1)

theorem missing_in_risk (hw : R ∈ tr univ c k) (hs : S ⊆ R)
    (ha : ∀ z ∈ S, c z ≠ c x) :
    (missingLinks H S x (t+2)).card ≤ observed (risk H c (t+2) x) R := by
  let f : ↥S ↪ V := Function.Embedding.subtype (· ∈ S)
  let D := missingLinks H S x (t+2)
  have hD : D.image (fun E => E.map f) ⊆ (risk H c (t+2) x).filter (· ⊆ R) := by
    intro T hT
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hT
    obtain ⟨hP,hno⟩ := mem_filter.mp hp
    have hS : P.map f ⊆ S := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact u.property
    have hC : (P.map f).card=t+1 := by rw [card_map]; exact all_mem.mp hP
    have hsub := hS.trans hs
    have hn : x ∉ P.map f := fun h => ha _ (hS h) rfl
    have hh : c x ∉ (P.map f).image c := by
      intro h
      obtain ⟨a,ha',he⟩ := mem_image.mp h
      exact ha a (hS ha') he
    have htr : insert x (P.map f) ∈ tr univ c (t+2) :=
      addone (U:=P.map f) (mt.mpr ⟨Subset.refl _,hC,(mt.mp hw).2.2.mono hsub⟩)
        (mem_univ _) (subset_univ _) hh
    have hm : insert x (P.map f) ∈ tr univ c (t+2) \ H := mem_sdiff.mpr ⟨htr,hno⟩
    exact mem_filter.mpr ⟨mem_union_left _ (mem_family.mpr ⟨hn,hm⟩),hsub⟩
  have hh := card_le_card hD
  rwa [card_image_of_injective _ (map_injective f)] at hh

theorem core_representative_charge (hP : CorePair J k t a b) (hu : Uniform H (t+2))
    (hf : ¬ copy J H) (ht : 1 ≤ t) (hk : t+2 ≤ k)
    (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) (hxy : c x=c y)
    (hw : R ∈ tr univ c k) (hW : R.powersetCard (t+2) ⊆ trimmed H k (t+2))
    (hd : Disjoint R E) :
    rate k t ≤ observed (risk H c (t+2) x) R+observed (risk H c (t+2) y) R := by
  by_contra! h
  obtain ⟨S,hs,hc,ha⟩ := omit_one hw (c x)
  have hb : ∀ z ∈ S, c z ≠ c y := by rw [← hxy]; exact ha
  have h₁ (z) (hz : z ∈ S) : rich H k (t+2) {x,z} := by
    obtain ⟨_,_,_,hh⟩ := local_risk hw hs ha (H:=H) (t:=t) hc z hz (by omega)
    exact hh
  have h₂ (z) (hz : z ∈ S) : rich H k (t+2) {y,z} := by
    obtain ⟨_,_,_,hh⟩ := local_risk hw hs hb (H:=H) (t:=t) hc z hz (by omega)
    exact hh
  have hSub : S.powersetCard (t+2) ⊆ H := fun T hT =>
    (mem_filter.mp (hW (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hT).1.trans hs,(mem_powersetCard.mp hT).2⟩))).1
  have hR : PairwiseRich H k (t+2) S := fun _ ha _ hb =>
    full_rich (by omega) hk (mt.mp hw).2.1 hW _ (hs ha) _ (hs hb)
  have hDis := hd.mono_left hs
  have hC := panel_core_charge hu hP.uniform (by omega) hk hP.card_ground hc hP.distinct hP.separate
    hf he hx hy hn hDis hSub hR h₁ h₂ hP.left_charge hP.right_charge
  have h₁' := missing_in_risk (H:=H) (t:=t) hw hs ha
  have h₂' := missing_in_risk (H:=H) (t:=t) hw hs hb
  unfold rate at h h₁' h₂'
  have hK : t+2-2=t := by omega
  rw [hK] at hC
  omega

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {S E R : Finset V} {x y : V} {a b : W}
variable {k t d m a₁ b₁ : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

theorem core_sum_charges (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1 ≤ t) (hk : t+2 ≤ k) (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y)
    (hxy : c x = c y) (hb : ∀ i, b₁ ≤ width c i)
    (hs : shortfall H c (t+2) ≤ a₁*nV^(t+1)) :
    (tr univ c k).card * (rate k t*b₁^(t+1)) ≤
      ((risk H c (t+2) x).card+(risk H c (t+2) y).card)*(tr univ c k).card +
      ((a₁+(t+2))*nV^(k-1))*(rate k t*b₁^(t+1)) := by
  let R := tr univ c k
  let G := supersets (tr univ c (t+2) \ trimmed H k (t+2)) k
  let D := G ∪ R.filter (fun W => ¬ Disjoint W E)
  have h₁ : G.card ≤ a₁*nV^(k-1) := by
    have h := sup_bound (absent_uniform c (trimmed H k (t+2)) (t+2)) hk
    apply (h.trans (Nat.mul_le_mul_right _ hs)).trans_eq
    rw [mul_assoc,← pow_add,show t+1+(k-(t+2))=k-1 by omega]
  have h₂ := cover_count (H := R) (r := k) (fun _ h => (mt.mp h).2.1) (by omega) E
  rw [hu _ he] at h₂
  have hD : D.card ≤ (a₁+(t+2))*nV^(k-1) := by
    rw [add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
  let X := risk H c (t+2) x
  let Y := risk H c (t+2) y
  have hv (W) (hw : W ∈ R) : rate k t ≤ observed X W + observed Y W +
      (if W ∈ D then rate k t else 0) := by
    split
    · omega
    rename_i h
    have hs : W ∉ G := fun hg => h (mem_union_left _ hg)
    have hdis : Disjoint W E := by
      by_contra hh
      exact h (mem_union_right _ (mem_filter.mpr ⟨hw,hh⟩))
    rw [add_zero]
    exact core_representative_charge hP hu hf ht hk he hx hy hn hxy hw (complete_reps hw hs) hdis
  have hh := sum_le_sum hv
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hh
  have h₃ : (R.filter (· ∈ D)).card ≤ (a₁+(t+2))*nV^(k-1) :=
    (card_le_card (fun _ h => (mem_filter.mp h).2 : R.filter (· ∈ D) ⊆ D)).trans hD
  have ha := Nat.mul_le_mul_right (b₁^(t+1)) hh
  rw [add_mul,add_mul,mul_assoc,mul_assoc _ (rate k t)] at ha
  refine ha.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ h₃))
  rw [add_mul]
  exact Nat.add_le_add (obs_total c hb (risk_uni hu c x)) (obs_total c hb (risk_uni hu c y))
theorem core_anchor_fee (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1 ≤ t) (hk : t+2 ≤ k) (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y)
    (hxy : c x = c y) (hb : ∀ i, b₁ ≤ width c i)
    (hs : shortfall H c (t+2) ≤ a₁*nV^(t+1)) (hl : nV ≤ 2*k*b₁) :
    rate k t*b₁^(t+1) ≤ deg (tr univ c (t+2) \ H) {x} +
      deg (tr univ c (t+2) \ H) {y} + pairFee k t a₁*nV^t := by
  let R := tr univ c k
  have hp : 0 < nV := Fintype.card_pos_iff.mpr ⟨x⟩
  have h₁ : b₁ ≤ nV := (hb (c x)).trans (card_le_univ _)
  have h₂ : b₁^k ≤ R.card := reps_min hb
  have h₃ : nV^k ≤ (2*k)^k*R.card := by
    have h := Nat.pow_le_pow_left hl k
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ h₂)
  have h₄ : 0 < R.card := (pow_pos (Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hl; omega) : 0 < b₁) k).trans_le h₂
  have hh := core_sum_charges hu hP hf ht hk he hx hy hn hxy hb hs
  have hg : (a₁+(t+2))*nV^(k-1)*(rate k t*b₁^(t+1)) ≤
      R.card*((a₁+(t+2))*rate k t*(2*k)^k*nV^t) := by
    calc
      _ ≤ (a₁+(t+2))*nV^(k-1)*(rate k t*nV^(t+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
      _ = (a₁+(t+2))*rate k t*(nV^(k-1)*nV)*nV^t := by ring
      _ = (a₁+(t+2))*rate k t*nV^k*nV^t := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ (a₁+(t+2))*rate k t*((2*k)^k*R.card)*nV^t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
      _ = _ := by ring
  have ha := Nat.mul_le_mul_right R.card (Nat.add_le_add
    (risk_bound H c (by omega : 3 ≤ t+2) x) (risk_bound H c (by omega : 3 ≤ t+2) y))
  rw [Nat.add_sub_cancel] at ha
  apply Nat.le_of_mul_le_mul_left _ h₄
  refine hh.trans ((Nat.add_le_add ha hg).trans_eq ?_)
  unfold pairFee R
  ring
end GeneralExtension
end


section
open Finset Turan Faces QLayer ManyParts
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V I W : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype W] [DecidableEq W] {J : Graph W} {H : Graph V}
variable {P Q E T : Finset W} {k t : ℕ}

def linearCore (J : Graph W) :=
  ∀ E ∈ J, ∀ T ∈ J, E ≠ T → (E ∩ T).card ≤ 1

theorem small_inter {P T : Finset W} (hP : P.card=2) (he : ¬ P ⊆ T) :
    (P ∩ T).card ≤ 1 := by
  by_contra! h
  have hh : P ∩ T=P := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact he (hh ▸ inter_subset_right)

theorem full_linear_witness (h : copy J H) (hJ : linearCore J) (hk : Fintype.card W=k+1) :
    ∃ (S : Finset V) (F : Graph V) (g : W ↪ V), Witness H k (F.filter (· ⊆ S)).card S F ∧ Ground g=S ∧
      (∀ E ∈ J, E.map g ∈ F) ∧ ∀ E ∈ F, E ⊆ S → 3 ≤ E.card → E ∈ J.image (·.map g) := by
  classical
  obtain ⟨g,hcore,f,hadd⟩ := h
  let S := Ground g
  let F₁ := J.image (fun E => E.map g)
  let F₂ := (pairsToFill J).image f
  let F := F₁ ∪ F₂
  have hsub : F ⊆ H := by
    intro E hE
    rcases mem_union.mp hE with h|h
    · obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      exact hcore T ht
    obtain ⟨P,hp,rfl⟩ := mem_image.mp h
    exact (hadd.1 P hp).1
  have hpriv (E) (hE : E ∈ F) (T) (hT : T ∈ F) (hne : E ≠ T) : E ∩ T ⊆ S := by
    rcases mem_union.mp hE with hE|hE
    · obtain ⟨E,he,rfl⟩ := mem_image.mp hE
      exact inter_subset_left.trans (map_subset_map.mpr (subset_univ _))
    rcases mem_union.mp hT with hT|hT
    · obtain ⟨T,ht,rfl⟩ := mem_image.mp hT
      exact inter_subset_right.trans (map_subset_map.mpr (subset_univ _))
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hE
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hT
    exact hadd.2 P hp Q hq (fun h => hne (congrArg f h))
  have cross {E P : Finset W} (he : E ∈ J) (hp : P ∈ pairsToFill J) :
      (E.map g ∩ f P).card ≤ 1 := by
    have hh (x) (hx : x ∈ E.map g ∩ f P) : x ∈ (E ∩ P).map g := by
      rw [map_inter]
      obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hx₁,(hadd.1 P hp).2 ▸ mem_inter.mpr
        ⟨hx₂,map_subset_map.mpr (subset_univ E) hx₁⟩⟩
    exact (card_le_card hh).trans (by
      rw [card_map,inter_comm]
      exact small_inter (all_mem.mp (mem_filter.mp hp).1) ((mem_filter.mp hp).2 E he))
  have hlin (E) (he : E ∈ F) (T) (ht : T ∈ F) (hne : E ≠ T) : (E ∩ T).card ≤ 1 := by
    have hP := hpriv E he T ht hne
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp ht with ht|ht
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp he
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
      rw [← map_inter,card_map]
      exact hJ A hA B hB (fun h => hne (congrArg (·.map g) h))
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp he
      obtain ⟨P,hP',rfl⟩ := mem_image.mp ht
      exact cross hA hP'
    · obtain ⟨P,hP',rfl⟩ := mem_image.mp he
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
      rw [inter_comm]
      exact cross hA hP'
    obtain ⟨P,hp,rfl⟩ := mem_image.mp he
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp ht
    have h₀ : f P ∩ f Q ⊆ (P ∩ Q).map g := by
      rw [map_inter,← (hadd.1 P hp).2,← (hadd.1 Q hq).2]
      intro x hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hP hx⟩,mem_inter.mpr ⟨hb,hP hx⟩⟩
    exact (card_le_card h₀).trans (by
      rw [card_map]
      have hp' := all_mem.mp (mem_filter.mp hp).1
      have hq' := all_mem.mp (mem_filter.mp hq).1
      exact small_inter hp' (fun h => hne (congrArg f (eq_of_subset_of_card_le h (by omega)))))
  refine ⟨S,F,g,⟨(ground_size g).trans hk,hsub,?_,?_,hpriv,?_,rfl⟩,rfl,
    fun E he => mem_union_left _ (mem_image_of_mem (·.map g) he),?_⟩
  · intro x hx y hy hne
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    let P : Finset W := {a,b}
    have hP : P.card=2 := card_pair (fun e => hne (congrArg g e))
    by_cases h : ∃ E ∈ J, P ⊆ E
    · obtain ⟨E,he,hE⟩ := h
      exact ⟨E.map g,mem_union_left _ (mem_image_of_mem _ he),mem_map_of_mem g (hE (by simp [P])),
        mem_map_of_mem g (hE (by simp [P]))⟩
    push Not at h
    have hp : P ∈ pairsToFill J := mem_filter.mpr ⟨all_mem.mpr hP,h⟩
    have hh := (hadd.1 P hp).2
    exact ⟨f P,mem_union_right _ (mem_image_of_mem _ hp),
      (mem_inter.mp (hh.symm ▸ mem_map_of_mem g (by simp [P] : a ∈ P))).1,
      (mem_inter.mp (hh.symm ▸ mem_map_of_mem g (by simp [P] : b ∈ P))).1⟩
  · intro E he T ht hne x hx hx' y hy hy'
    exact card_le_one.mp (hlin E he T ht hne) x (mem_inter.mpr ⟨hx,hx'⟩) y (mem_inter.mpr ⟨hy,hy'⟩)
  · intro E he
    rcases mem_union.mp he with he|he
    · obtain ⟨T,hT,rfl⟩ := mem_image.mp he
      exact Or.inl (map_subset_map.mpr (subset_univ _))
    obtain ⟨P,hp,rfl⟩ := mem_image.mp he
    exact Or.inr (by rw [(hadd.1 P hp).2,card_map]; exact all_mem.mp (mem_filter.mp hp).1)
  intro E he hs hE
  rcases mem_union.mp he with he|he
  · exact he
  obtain ⟨P,hP,rfl⟩ := mem_image.mp he
  have h₁ : ((f P) ∩ S).card=2 := by rw [(hadd.1 P hP).2,card_map]; exact all_mem.mp (mem_filter.mp hP).1
  rw [inter_eq_left.mpr hs] at h₁
  omega

theorem linear_witness (h : copy J H) (hJ : linearCore J) (hk : Fintype.card W=k+1) :
    ∃ d S F, Witness H k d S F := by
  obtain ⟨S,F,g,hW,_,_,_⟩ := full_linear_witness h hJ hk
  exact ⟨_,S,F,hW⟩

theorem build_linear (q : Grid V I t) {L : Graph V}
    (hJ : linearCore J) (hk : Fintype.card W=Fintype.card I+1)
    (hg : q.good L) (hs : q.safe L 1) (hh : q.hits L) :
    q.base.card+L.card ≤ ex (t+2) (Fintype.card V) (restrictedCopy J) := by
  apply Realized.bound
  refine ⟨V,inferInstance,inferInstance,q.aug L,rfl,q.uni hg,⟨?_,?_⟩,q.count_aug hg⟩
  · rw [hk,Nat.add_sub_cancel]
    exact q.uncol_aug hh
  intro h
  obtain ⟨d,S,F,hw⟩ := linear_witness h hJ hk
  exact q.excludes hg (fun E he x hx hxe F hf y hy hyf =>
    have ht := hs E he x hx hxe F hf y hy hyf
    ⟨ht.1,Or.inr (ht.2.resolve_left (by decide : ¬ (1:ℕ)=0))⟩) ⟨S,F,hw⟩

theorem wing_linear (q : Grid V I t) {X Y : Graph V}
    (hJ : linearCore J) (hk : Fintype.card W=Fintype.card I+1)
    (hx : X ⊆ q.P t) (hy : Y ⊆ q.P t) (hu : X.Nonempty) (hw : Y.Nonempty)
    (hc : ∀ T ∈ X, ∀ U ∈ Y, ¬Disjoint T U) :
    q.base.card + ((q.P (t+1)).card + q.A.card*X.card + q.B.card*Y.card) ≤
      ex (t+2) (Fintype.card V) (restrictedCopy J) := by
  rw [← q.wing_count Subset.rfl Subset.rfl hx hy]
  refine build_linear q hJ hk (q.wing_good Subset.rfl Subset.rfl hx hy) ?_
    (q.wing_hits Subset.rfl Subset.rfl hu hw (q.nonempty _) (q.nonempty _))
  intro E he x ha hxe T ht y hb hyt
  have m := q.wing_left Subset.rfl hy he ha hxe
  have n := q.wing_right Subset.rfl hx ht hb hyt
  have ne : E ≠ T := by
    rintro rfl
    exact disjoint_left.mp (front_far q.AB (q.DA hy) _ n) ha hxe
  obtain ⟨a,_,W,hW,rfl⟩ := front_mem.mp m
  obtain ⟨b,_,Z,hZ,rfl⟩ := front_mem.mp n
  obtain ⟨z,h₁,h₂⟩ := not_disjoint_iff.mp (hc _ hW _ hZ)
  exact ⟨⟨z,mem_insert_of_mem h₁,mem_insert_of_mem h₂⟩,Or.inr ne⟩

theorem common_linear (q : Grid V I t) {S : Finset V}
    (hJ : linearCore J) (hk : Fintype.card W=Fintype.card I+1) (hs : S ∈ q.P 1) :
    q.base.card+(q.P (t+1)).card+(q.A.card+q.B.card)*(q.hitsSet S).card ≤
      ex (t+2) (Fintype.card V) (restrictedCopy J) := by
  have hp := q.touch_pos hs le_rfl
  rw [add_mul,add_assoc,← add_assoc (q.P _).card]
  apply wing_linear q hJ hk q.touch_sub q.touch_sub hp hp
  intro T ht U hu
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2
  have he := card_le_one.mp (mt.mp hs).2.1.le x hx' y hy'
  subst y
  exact not_disjoint_iff.mpr ⟨_,hx,hy⟩

theorem meet_fixed_linear (q : Grid V I t) {S : Finset V}
    (hJ : linearCore J) (hk : Fintype.card W=Fintype.card I+1) (hs : S ∈ q.P t) :
    q.base.card+(q.P (t+1)).card+(q.A.card*(q.hitsSet S).card+q.B.card) ≤
      ex (t+2) (Fintype.card V) (restrictedCopy J) := by
  have hc (T) (ht : T ∈ q.hitsSet S) (U) (hu : U ∈ ({S} : Graph V)) : ¬Disjoint T U := by
    rw [mem_singleton.mp hu]
    exact (mem_filter.mp ht).2
  have hh := wing_linear q hJ hk q.touch_sub (singleton_subset_iff.mpr hs)
    (q.touch_pos hs q.pos) (singleton_nonempty _) hc
  rw [card_singleton,mul_one] at hh
  omega

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {U S E T : Finset V} {x y : V} {a : W}
variable {k r m j : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

theorem pin_one_core (hu : Uniform H r) (hJ : Uniform J r) (hr : 3 ≤ r)
    (hc : Fintype.card W=k+1) (hs : S.card=k) (hx : x ∉ S)
    (hOld : S.powersetCard r ⊆ H) (hRich : PairwiseRich H k r S)
    (hX : ∀ z ∈ S, rich H k r {x,z})
    (A : Finset ↥((univ : Finset W).erase a)) (L : Finset V)
    (hL : L ⊆ S) (hCard : A.card=L.card)
    (hTarget : ∀ T ∈ J, a ∈ T →
      (T.erase a).subtype (· ∈ (univ : Finset W).erase a)=A ∧ insert x L ∈ H) :
    copy J H := by
  classical
  let X := (univ : Finset W).erase a
  have hXcard : Fintype.card ↥X=k := by
    rw [Fintype.card_coe,show X=univ.erase a from rfl,card_erase_of_mem (mem_univ _),card_univ,hc]
    omega
  obtain ⟨p,hp,hp'⟩ := ManyParts.Core.embed_pair (A:=A) S L (hs.trans hXcard.symm) hL hCard
  let f (u : W) := if h : u ∈ X then p ⟨u,h⟩ else x
  have fa : f a=x := by simp [f,X]
  have hf (u : W) (h : u ≠ a) : f u ∈ S := by
    have h' : u ∈ X := mem_erase.mpr ⟨h,mem_univ _⟩
    change (if h : u ∈ X then p ⟨u,h⟩ else x) ∈ S
    rw [dif_pos h',← hp]
    exact mem_map_of_mem _ (mem_univ _)
  have inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i=a
    · subst i
      by_contra hj
      exact hx (by rw [← fa,hij]; exact hf _ (fun he => hj he.symm))
    by_cases hj : j=a
    · subst j
      exact (hx (by rw [← fa,← hij]; exact hf _ hi)).elim
    have hi' : i ∈ X := mem_erase.mpr ⟨hi,mem_univ _⟩
    have hj' : j ∈ X := mem_erase.mpr ⟨hj,mem_univ _⟩
    exact congrArg Subtype.val (p.injective (by simpa only [f,dif_pos hi',dif_pos hj'] using hij))
  let g : W ↪ V := ⟨f,inj⟩
  have hmap (T : Finset W) (ht : T ⊆ X) :
      T.map g = (T.subtype (· ∈ X)).map p := by
    ext y
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨⟨u,ht hu⟩,mem_subtype.mpr hu,by change p ⟨u,ht hu⟩=f u; simp only [f,dif_pos (ht hu)]⟩
    intro h
    obtain ⟨u,hu,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨u,mem_subtype.mp hu,by change f u=p u; exact dif_pos u.property⟩
  have hcore (T) (hT : T ∈ J) : T.map g ∈ H := by
    by_cases h : a ∈ T
    · obtain ⟨h₁,h₂⟩ := hTarget T hT h
      have ht : T.erase a ⊆ X := fun u hu => mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_univ _⟩
      have hh : (T.erase a).map g=L := by rw [hmap _ ht,h₁,hp']
      rwa [← hh,← show g a=x from fa,← map_insert,insert_erase h] at h₂
    apply hOld
    refine mem_powersetCard.mpr ⟨?_,by rw [card_map,hJ _ hT]⟩
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    exact hf _ (fun he => h (he ▸ hu))
  apply copy_from_rich hu hr hc hcore
  intro P hP
  obtain ⟨u,w,huw,rfl⟩ := card_eq_two.mp (all_mem.mp (mem_filter.mp hP).1)
  rw [show ({u,w} : Finset W).map g = {g u,g w} by simp]
  by_cases h : u=a
  · subst u
    rw [show g a=x from fa]
    exact hX _ (hf _ huw.symm)
  by_cases h' : w=a
  · subst w
    rw [show g a=x from fa,Finset.pair_comm]
    exact hX _ (hf _ huw)
  exact hRich _ (hf _ h) _ (hf _ h') (fun he => huw (g.injective he))

theorem scarce_core_link (hu : Uniform H r) (hJ : Uniform J r) (hr : 3 ≤ r)
    (hc : Fintype.card W=k+1) (hs : S.card=k) (hx : x ∉ S)
    (hOld : S.powersetCard r ⊆ H) (hRich : PairwiseRich H k r S)
    (hX : ∀ z ∈ S, rich H k r {x,z}) (hJ1 : deg J {a} ≤ 1)
    (hL : ∃ T ∈ S.powersetCard (r-1), insert x T ∈ H) :
    copy J H := by
  by_cases h : (J.filter (a ∈ ·)).Nonempty
  · obtain ⟨E,he⟩ := h
    obtain ⟨F,hF,hFan⟩ := hL
    let X := (univ : Finset W).erase a
    let A := (E.erase a).subtype (· ∈ X)
    have hLocal : (J.filter (a ∈ ·)).card≤1 := by
      unfold deg at hJ1
      simpa only [singleton_subset_iff] using hJ1
    have ha : a ∈ E := (mem_filter.mp he).2
    have ha' : E.erase a ⊆ X := fun u hu => mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_univ _⟩
    have hsize : A.card=F.card := by
      have hm := congrArg Finset.card (subtype_map_of_mem ha')
      rw [card_map,card_erase_of_mem ha,hJ _ (mem_filter.mp he).1] at hm
      exact hm.trans (mem_powersetCard.mp hF).2.symm
    refine pin_one_core hu hJ hr hc hs hx hOld hRich hX A F (mem_powersetCard.mp hF).1 hsize ?_
    intro T hT ht
    have hEq := card_le_one.mp hLocal _ (mem_filter.mpr ⟨hT,ht⟩) _ he
    exact ⟨by rw [hEq],hFan⟩
  refine pin_one_core (a:=a) hu hJ hr hc hs hx hOld hRich hX ∅ ∅ (empty_subset _) rfl ?_
  intro T hT ht
  exact (h ⟨T,mem_filter.mpr ⟨hT,ht⟩⟩).elim

theorem reps_extend (ht : T ∈ tr U c j) (hj : j ≤ k) (hm : ∀ i, m ≤ (part U c i).card) :
    m^(k-j) ≤ deg (tr U c k) T := by
  let I := univ \ T.image c
  let D := (tr U c (k-j)).filter (fun E => E.image c=I)
  have hI : I.card=k-j := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_image_of_injOn (mt.mp ht).2.2,(mt.mp ht).2.1]
  have hc := prod_le_prod' (s:=I) (fun i _ => hm i)
  rw [prod_const,hI,← count_one U c I hI] at hc
  have hsub (E) (he : E ∈ D) : Disjoint T E := by
    obtain ⟨_,hE⟩ := mem_filter.mp he
    apply disjoint_left.mpr
    intro x hx hy
    have hi := mem_image_of_mem c hy
    rw [hE] at hi
    exact (mem_sdiff.mp hi).2 (mem_image_of_mem _ hx)
  have hinj : Set.InjOn (fun E => T ∪ E) (D : Set (Finset V)) := by
    intro E he F hf h
    have hh (A : Finset V) (h : Disjoint T A) : (T ∪ A) \ T=A := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun he => ⟨Or.inr he,fun h' => disjoint_left.mp h h' he⟩⟩
    exact (hh _ (hsub E he)).symm.trans ((congrArg (· \ T) h).trans (hh _ (hsub F hf)))
  have hh : D.image (fun E => T ∪ E) ⊆ (tr U c k).filter (T ⊆ ·) := by
    intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    obtain ⟨he',hE⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mt.mpr ⟨union_subset (mt.mp ht).1 (mt.mp he').1,?_,?_⟩,subset_union_left⟩
    · rw [card_union_of_disjoint (hsub E he),(mt.mp ht).2.1,(mt.mp he').2.1]
      omega
    intro x hx y hy heq
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact (mt.mp ht).2.2 hx hy heq
    · exact ((mem_sdiff.mp (hE ▸ mem_image_of_mem c hy)).2 (heq ▸ mem_image_of_mem c hx)).elim
    · exact ((mem_sdiff.mp (hE ▸ mem_image_of_mem c hx)).2 (heq.symm ▸ mem_image_of_mem c hy)).elim
    exact (mt.mp he').2.2 hx hy heq
  have hh' := card_le_card hh
  rw [card_image_of_injOn hinj,← show deg (tr U c k) T=((tr U c k).filter (T ⊆ ·)).card from rfl] at hh'
  exact hc.trans hh'

theorem complete_link_reps (hG : G ⊆ tr U c (r-1)) (hk : r ≤ k)
    (hm : ∀ i, m ≤ (part U c i).card)
    (h : (tr univ c r \ trimmed H k r).card*nV^(k-r)*k.choose (r-1) < G.card*m^(k-(r-1))) :
    ∃ S ∈ tr U c k, S.powersetCard r ⊆ trimmed H k r ∧ ∃ T ∈ G, T ⊆ S := by
  classical
  by_contra! hn
  let bad := supersets (tr univ c r \ trimmed H k r) k
  let F := tr U c k
  have hf (S) (hs : S ∈ F) : observed G S ≤ if S ∈ bad then k.choose (r-1) else 0 := by
    split
    · apply (card_le_card (show G.filter (· ⊆ S) ⊆ S.powersetCard (r-1) from
        fun T hT => mem_powersetCard.mpr ⟨(mem_filter.mp hT).2,(mt.mp (hG (mem_filter.mp hT).1)).2.1⟩)).trans_eq
      rw [card_powersetCard,(mt.mp hs).2.1]
    rename_i hne
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem (fun T hT => hn S hs (complete_reps hs hne) T
      (mem_filter.mp hT).1 (mem_filter.mp hT).2)
  have h₁ := sum_le_sum hf
  rw [obs_sum,← sum_filter,sum_const,smul_eq_mul] at h₁
  have h₂ := sum_le_sum (s:=G) (fun T ht => reps_extend (hG ht) (by omega) hm)
  rw [sum_const,smul_eq_mul] at h₂
  have h₃ : (F.filter (· ∈ bad)).card ≤ (tr univ c r \ trimmed H k r).card*nV^(k-r) :=
    (card_le_card (fun _ h => (mem_filter.mp h).2 : _ ⊆ bad)).trans
      (sup_bound (absent_uniform c (trimmed H k r) r) hk)
  exact (not_le_of_gt h) (h₂.trans (h₁.trans (Nat.mul_le_mul_right _ h₃)))

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {U S E T : Finset V} {x y : V} {a b : W}
variable {k r m j n t : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

theorem increment_low (hk : 0 < k) (hr : 1 ≤ r) :
    turan k (r+1) n+(k-1).choose r*(n/k)^r ≤ turan k (r+1) (n+1) := by
  let w := sizes k n
  let i : Fin k := ⟨0,hk⟩
  let s := Function.update w i (w i+1)
  let U := univ.erase i
  have hi : i ∉ U := notMem_erase _ _
  have hU : U.card=k-1 := by simp [U]
  have hs : ∑ j,s j=n+1 := by
    have h := sum_update_of_mem (s:=univ) (f:=w) (mem_univ i) (w i+1)
    have hh := add_sum_erase (s:=univ) w (mem_univ i)
    change w i+∑ j ∈ U,w j=∑ j,w j at hh
    rw [sizes_sum k n hk] at hh
    unfold s
    rw [h]
    have hU' : univ \ ({i} : Finset (Fin k)) = U := by ext j; simp [U]
    rw [hU']
    omega
  have he : elementary U s r=elementary U w r :=
    elem_congr (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _) r
  have he' : elementary U s (r+1)=elementary U w (r+1) :=
    elem_congr (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _) (r+1)
  have h₁ := elem_add w hi r
  have h₂ := elem_add s hi r
  rw [insert_erase (mem_univ i)] at h₁ h₂
  have hsi : s i=w i+1 := Function.update_self _ _ _
  rw [he,he',hsi] at h₂
  have h₃ := elem_low (U:=U) (s:=w) (m:=n/k) (fun i _ => Nat.le_add_right _ _) r
  rw [hU] at h₃
  have h₄ := elem_upper s (show 2 ≤ r+1 by omega) hk (by simp) hs
  change elementary univ w (r+1)+_ ≤ _
  linarith only [h₁,h₂,h₃,h₄]

theorem copy_induced (A : Finset V) (h : copy J (DegreeCost.induced H A)) : copy J H := by
  obtain ⟨g,hG,f,hf⟩ := h
  let e := Function.Embedding.subtype (· ∈ A)
  let g' := g.trans e
  refine ⟨g',fun T hT => ?_,fun T => (f T).map e,?_⟩
  · simpa only [g',← map_map] using (mem_filter.mp (hG T hT)).2
  refine ⟨?_,?_⟩
  · intro P hp
    obtain ⟨he,hh⟩ := hf.1 P hp
    refine ⟨(mem_filter.mp he).2,?_⟩
    rw [show Ground g' = (Ground g).map e by simp only [Ground,g',map_map],
      show P.map g' = (P.map g).map e by simp only [g',map_map],← map_inter,hh]
  intro P hp Q hq hpq
  rw [show Ground g' = (Ground g).map e by simp only [Ground,g',map_map],← map_inter,map_subset_map]
  exact hf.2 P hp Q hq hpq

theorem link_uniform {s : ℕ} (hu : Uniform H (s+1)) (x : V) :
    Uniform (family H x) s := by
  intro E he
  obtain ⟨hn,hE⟩ := mem_family.mp he
  have h := hu _ hE
  rw [card_insert_of_notMem hn] at h
  omega

def cleanWithin (H : Graph V) (U : Finset V) (c : V → Fin k) :=
  ∀ E ∈ H, Set.InjOn c ↑(E ∩ U)

theorem link_full_subset (hu : Uniform H (t+2)) (ht : 1 ≤ t) (hf : cleanWithin H U c) (x : V) :
    ∃ G : Graph V, G ⊆ tr (U ∩ friends H k (t+2) x) c (t+1) ∧
      G ⊆ family H x ∧ deg H {x} ≤ G.card+((univ \ U).card+reserve k (t+2))*nV^t := by
  let C := U ∩ friends H k (t+2) x
  let G := (family H x).filter (· ⊆ C)
  have h₀ : Uniform (family H x) (t+1) := link_uniform hu x
  have hsub : G ⊆ tr C c (t+1) := by
    intro E he
    obtain ⟨hE,hC⟩ := mem_filter.mp he
    obtain ⟨_,hh⟩ := mem_family.mp hE
    exact mt.mpr ⟨hC,h₀ _ hE,fun y hy z hz heq => hf _ hh
      (mem_inter.mpr ⟨mem_insert_of_mem hy,(mem_inter.mp (hC hy)).1⟩)
      (mem_inter.mpr ⟨mem_insert_of_mem hz,(mem_inter.mp (hC hz)).1⟩) heq⟩
  let D := (family H x).filter (fun E => ¬Disjoint E (univ \ U))
  have hD := cover_count h₀ (show 1 ≤ t+1 by omega) (univ \ U)
  have hc : family H x ⊆ (G ∪ D) ∪ family (weakStar H k (t+2) x) x := by
    intro E hE
    by_cases hs : E ⊆ C
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hE,hs⟩))
    obtain ⟨y,hy,hn⟩ := not_subset.mp hs
    by_cases hy' : y ∈ U
    · obtain ⟨hny,h⟩ := mem_family.mp hE
      have h' : ¬ rich H k (t+2) {x,y} := by
        intro h
        exact hn (mem_inter.mpr ⟨hy',friend_mem.mpr ⟨(fun he => hny (he ▸ hy)),h⟩⟩)
      exact mem_union_right _ (mem_family.mpr ⟨hny,weak_mem.mpr
        ⟨h,mem_insert_self _ _,y,mem_insert_of_mem hy,(fun he => hny (he ▸ hy)),h'⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hE,
      fun hd => disjoint_left.mp hd hy (mem_sdiff.mpr ⟨mem_univ _,hy'⟩)⟩))
  have h₁ := (card_le_card hc).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have h₂ : (family (weakStar H k (t+2) x) x).card ≤ reserve k (t+2)*nV^(t+2-2) := by
    rw [family_card]
    exact (card_filter_le _ _).trans (weak_bound H x k (by omega : 3 ≤ t+2))
  refine ⟨G,hsub,filter_subset _ _,?_⟩
  rw [family_card] at h₁
  have he : t+1-1=t := by omega
  rw [he] at hD
  have hD' : D.card ≤ (univ \ U).card*nV^t := hD
  rw [show t+2-2=t by omega] at h₂
  linarith only [h₁,h₂,hD']

theorem sparse_class (hu : Uniform H (t+2)) (hJ : Uniform J (t+2))
    (hW : Fintype.card W=k+1) (hf : ¬copy J H) (ht : 1 ≤ t) (hk : t+2 ≤ k)
    (hA : deg J {a}≤1) (hU : cleanWithin H U c)
    (he : shortfall H c (t+2)*nV^(k-(t+2))*k.choose (t+1)+
      ((univ \ U).card+reserve k (t+2))*nV^t*m^(k-(t+1)) < deg H {x}*m^(k-(t+1))) :
    ∃ i, (part (U ∩ friends H k (t+2) x) c i).card < m := by
  by_contra! hn
  obtain ⟨G,hG,hFan,hcap⟩ := link_full_subset hu ht hU x
  have hh := Nat.mul_le_mul_right (m^(k-(t+1))) hcap
  have hj : (tr univ c (t+2) \ trimmed H k (t+2)).card*nV^(k-(t+2))*k.choose (t+1) <
      G.card*m^(k-(t+1)) := by
    change (tr univ c (t+2) \ trimmed H k (t+2)).card*nV^(k-(t+2))*k.choose (t+1)+
      ((univ \ U).card+reserve k (t+2))*nV^t*m^(k-(t+1)) < deg H {x}*m^(k-(t+1)) at he
    linarith only [he,hh]
  obtain ⟨S,hs,hS,hT⟩ := complete_link_reps hG hk hn hj
  have hS' := (mt.mp hs).1
  have hxS : x ∉ S := fun hi => (friend_mem.mp (mem_inter.mp (hS' hi)).2).1 rfl
  have h₁ : S.powersetCard (t+2) ⊆ H := fun E hE => (mem_filter.mp (hS hE)).1
  have h₂ := full_rich (by omega : 3 ≤ t+2) hk (mt.mp hs).2.1 hS
  have h₃ (z : V) (hz : z ∈ S) : rich H k (t+2) {x,z} := (friend_mem.mp (mem_inter.mp (hS' hz)).2).2
  obtain ⟨T,hT,hts⟩ := hT
  have hhT : T ∈ S.powersetCard (t+2-1) := mem_powersetCard.mpr
    ⟨hts,by have := (mt.mp (hG hT)).2.1; omega⟩
  exact hf (scarce_core_link hu hJ (by omega) hW (mt.mp hs).2.1 hxS h₁ h₂ h₃ hA
    ⟨T,hhT,(mem_family.mp (hFan hT)).2⟩)

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {U S E T : Finset V} {x y : V} {a b : W}
variable {k r m j n t : ℕ} {c f : V → Fin k}
local notation "nV" => Fintype.card V

theorem template_degree (hw : ∀ i, width c i ≤ m) (x : V) :
    deg (tr univ c (t+2)) {x} ≤ (k-1).choose (t+1)*m^(t+1) := by
  let U := (univ : Finset V).filter (fun y => c y ≠ c x)
  let I := univ.erase (c x)
  have hsub : family (tr univ c (t+2)) x ⊆ tr U c (t+1) := by
    intro T he
    obtain ⟨hn,hE⟩ := mem_family.mp he
    obtain ⟨he,hS,hc⟩ := mt.mp hE
    refine mt.mpr ⟨?_,?_,hc.mono (subset_insert _ _)⟩
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro h
      have heq := hc (mem_insert_of_mem hy) (mem_insert_self _ _) h
      exact hn (heq ▸ hy)
    rw [card_insert_of_notMem hn] at hS
    omega
  have hI : U.image c ⊆ I := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2,mem_univ _⟩
  have hh := card_le_card hsub
  rw [family_card,count U c (t+1) hI] at hh
  have hi : I.card=k-1 := by simp [I]
  have ht := elem_high (U:=I) (s:=fun i => (part U c i).card) (m:=m) (fun i _ =>
    (card_le_card (show part U c i ⊆ part univ c i from
      fun y hy => part_mem.mpr ⟨mem_univ _,(part_mem.mp hy).2⟩)).trans (hw i)) (t+1)
  rw [hi] at ht
  exact hh.trans ht

theorem degree_compare (H G : Graph V) (x : V) :
    deg H {x}+deg (G \ H) {x}=deg G {x}+deg (H \ G) {x} := by
  unfold deg
  let P (E : Finset V) := ({x} : Finset V) ⊆ E
  have he (A B : Graph V) : (A \ B).filter P=(A.filter P) \ (B.filter P) := by
    ext E
    simp only [mem_filter,mem_sdiff]
    tauto
  change (H.filter P).card+((G \ H).filter P).card =
    (G.filter P).card+((H \ G).filter P).card
  rw [he,he]
  have h₀ := card_sdiff_add_card_inter (H.filter P) (G.filter P)
  have h₁ := card_sdiff_add_card_inter (G.filter P) (H.filter P)
  rw [inter_comm] at h₀
  omega

theorem extra_degree (hu : Uniform H (t+2)) (ht : 1 ≤ t) (hc : cleanWithin H U c) (x : V) :
    deg (H \ tr univ c (t+2)) {x} ≤
      ((univ \ U).card+(part (U ∩ friends H k (t+2) x) c (c x)).card+reserve k (t+2))*nV^t := by
  let A := U ∩ friends H k (t+2) x
  let F := part A c (c x)
  let B := (univ \ U) ∪ F
  let L := family H x
  let D := L.filter (fun E => ¬Disjoint E B)
  let W := family (weakStar H k (t+2) x) x
  have hB : B.card ≤ (univ \ U).card+F.card := card_union_le ..
  have hsub : family (H \ tr univ c (t+2)) x ⊆ D ∪ W := by
    intro T hT
    obtain ⟨hn,h⟩ := mem_family.mp hT
    obtain ⟨he,htr⟩ := mem_sdiff.mp h
    have ht' : T ∈ L := mem_family.mpr ⟨hn,he⟩
    by_cases hd : Disjoint T B
    · have hU : T ⊆ U := fun y hy => by
        by_contra! h'
        exact disjoint_left.mp hd hy (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h'⟩))
      by_cases hf : T ⊆ friends H k (t+2) x
      · have hF : c x ∉ T.image c := by
          intro h
          obtain ⟨y,hy,heq⟩ := mem_image.mp h
          exact disjoint_left.mp hd hy (mem_union_right _ (part_mem.mpr ⟨mem_inter.mpr ⟨hU hy,hf hy⟩,heq⟩))
        have hsize := link_uniform (s:=t+1) hu x T ht'
        have hi : Set.InjOn c (T : Set V) := (hc _ he).mono (fun y hy =>
          mem_inter.mpr ⟨mem_insert_of_mem hy,hU hy⟩)
        exact (htr (addone (U:=T) (mt.mpr ⟨Subset.refl _,hsize,hi⟩) (mem_univ _) (subset_univ _) hF)).elim
      obtain ⟨y,hy,hf⟩ := not_subset.mp hf
      have hne : y ≠ x := fun h => hn (h ▸ hy)
      exact mem_union_right _ (mem_family.mpr ⟨hn,weak_mem.mpr ⟨he,mem_insert_self _ _,y,
        mem_insert_of_mem hy,hne,fun h => hf (friend_mem.mpr ⟨hne,h⟩)⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨ht',hd⟩)
  have hD : D.card ≤ B.card*nV^t := by
    have h := cover_count (link_uniform (s:=t+1) hu x) (show 1 ≤ t+1 by omega) B
    rw [show t+1-1=t by omega] at h
    exact h
  have hW : W.card ≤ reserve k (t+2)*nV^t := by
    unfold W
    rw [family_card]
    have hh := (card_filter_le (weakStar H k (t+2) x) (fun E => ({x} : Finset V) ⊆ E)).trans
      (weak_bound H x k (by omega : 3 ≤ t+2))
    simpa only [show t+2-2=t by omega] using hh
  have h₁ := (card_le_card hsub).trans (card_union_le ..)
  rw [family_card] at h₁
  change deg (H \ tr univ c (t+2)) {x} ≤ ((univ \ U).card+F.card+reserve k (t+2))*nV^t
  linarith only [h₁,hD,hW,Nat.mul_le_mul_right (nV^t) hB]

theorem charged_degrees (hu : Uniform H (t+2)) (hP : CorePair J k t a b)
    (hf : ¬copy J H) (ht : 1 ≤ t) (hk : t+2 ≤ k) (he : E ∈ H)
    (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) (hxy : c x=c y)
    {lo hi B D : ℕ} (hlo : ∀ i, lo ≤ width c i) (hhi : ∀ i, width c i ≤ hi)
    (hS : shortfall H c (t+2) ≤ D*nV^(t+1)) (hL : nV ≤ 2*k*lo)
    (he₁ : deg (H \ tr univ c (t+2)) {x} ≤ B*nV^t)
    (he₂ : deg (H \ tr univ c (t+2)) {y} ≤ B*nV^t) :
    deg H {x}+deg H {y}+rate k t*lo^(t+1) ≤
      2*(k-1).choose (t+1)*hi^(t+1)+(2*B+pairFee k t D)*nV^t := by
  have h₁ := degree_compare H (tr univ c (t+2)) x
  have h₂ := degree_compare H (tr univ c (t+2)) y
  have h₃ := core_anchor_fee hu hP hf ht hk he hx hy hn hxy hlo hS hL
  linarith only [h₁,h₂,h₃,he₁,he₂,template_degree (t:=t) hhi x,template_degree (t:=t) hhi y]

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {U : Finset V} {a b : W}
variable {k t n : ℕ} {c f : V → Fin k}
local notation "nV" => Fintype.card V

theorem balanced_width (hk : 0 < k) (hc : ∀ i j, width c i ≤ width c j+1) (i : Fin k) :
    nV/k ≤ width c i ∧ width c i ≤ nV/k+1 := by
  have ht := width_total c
  constructor
  · by_contra! h
    have hs := sum_lt_sum (s:=univ) (g:=fun _ : Fin k => nV/k)
      (fun j _ => show width c j ≤ nV/k from (hc j i).trans (by omega))
      ⟨i,mem_univ _,h⟩
    rw [ht,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hs
    rw [mul_comm] at hs
    exact (Nat.not_lt_of_ge (Nat.div_mul_le_self nV k) hs).elim
  by_contra! h
  have hs := sum_le_sum (s:=univ) (fun j _ => show nV/k+1 ≤ width c j from by
    have := hc i j
    omega)
  rw [ht,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hs
  have hh := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (nV/k))
  rw [mul_comm] at hh
  exact (Nat.not_lt_of_ge hs hh).elim

theorem width_change (hc : ∀ x ∈ U, f x=c x) (i : Fin k) :
    width f i ≤ width c i+(univ \ U).card := by
  apply (card_le_card (show part univ f i ⊆ part univ c i ∪ (univ \ U) from ?_)).trans
    (card_union_le _ _)
  intro x hx
  by_cases h : x ∈ U
  · exact mem_union_left _ (part_mem.mpr ⟨mem_univ _,(hc x h).symm.trans (part_mem.mp hx).2⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)

theorem move_bound (hc : ∀ x ∈ U, f x=c x) :
    (moved c f).card ≤ (univ \ U).card :=
  card_le_card (fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp hx).2 (hc x h).symm⟩)

theorem shortfall_bound (ht : 1 ≤ t) :
    shortfall H c (t+2) ≤ dist H (tr univ c (t+2))+reserve k (t+2)*nV^(t+1) := by
  let R := tr (univ : Finset V) c (t+2)
  let Q := trimmed H k (t+2)
  have h₀ : Q ⊆ H := filter_subset _ _
  have h₁ := trimmed_loss H k (r:=t+2) (by omega)
  rw [show t+2-1=t+1 by omega] at h₁
  have h₂ := sdiff_chain R H Q
  have h₃ := card_sdiff_add_card_eq_card h₀
  change H.card ≤ Q.card+_ at h₁
  change (R \ Q).card ≤ (H \ R).card+(R \ H).card+_
  omega

theorem vertex_degree_sum (hu : Uniform G (t+2)) :
    ∑ x : V, deg G {x} = G.card*(t+2) := by
  have h := incidence G 1 (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul,card_powersetCard,Nat.choose_one_right] at h
  rw [sum_congr rfl (fun E hE => hu E hE),sum_const,smul_eq_mul] at h
  rw [← h]
  apply sum_bij (fun x _ => {x})
  · intro x hx
    exact all_mem.mpr (by simp)
  · simp
  · intro P hP
    obtain ⟨x,rfl⟩ := card_eq_one.mp (all_mem.mp hP)
    exact ⟨x,mem_univ _,rfl⟩
  · simp

def typical (H : Graph V) (c : V → Fin k) (t : ℕ) : Finset V :=
  univ.filter (fun x => 16*(2*k)^(t+1)*deg (tr univ c (t+2) \ H) {x} ≤ nV^(t+1))

theorem typical_size (hn : 0 < nV) (L : ℕ)
    (hs : 8*L*16*(2*k)^(t+1)*(t+2)*(tr univ c (t+2) \ H).card ≤ nV^(t+2)) :
    8*L*(univ \ typical H c t).card ≤ nV := by
  let A := univ \ typical H c t
  let G := tr (univ : Finset V) c (t+2) \ H
  let R := 16*(2*k)^(t+1)
  have h₁ : A.card*nV^(t+1) ≤ R*(∑ x ∈ A,deg G {x}) := by
    have h := sum_le_sum (s:=A) (fun x hx => show nV^(t+1) ≤ R*deg G {x} from
      (Nat.lt_of_not_ge (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩))).le)
    rwa [sum_const,smul_eq_mul,← mul_sum] at h
  have h₂ : ∑ x ∈ A,deg G {x} ≤ G.card*(t+2) := by
    rw [← vertex_degree_sum (absent_uniform c H (t+2))]
    exact sum_le_sum_of_subset (subset_univ _)
  have he := Nat.mul_le_mul_left (8*L) (h₁.trans (Nat.mul_le_mul_left R h₂))
  have hh : (8*L*A.card)*nV^(t+1) ≤ nV*nV^(t+1) := by
    rw [← pow_succ']
    have hs' : 8*L*R*(t+2)*G.card ≤ nV^(t+1+1) := by
      simpa only [R,G,← mul_assoc,show t+1+1=t+2 by omega] using hs
    nlinarith only [he,hs']
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hn _)

theorem rate_le_coeff (hk : t+2 ≤ k) : rate k t ≤ (k-1).choose (t+1) := by
  have h := Nat.choose_succ_succ (k-2) t
  rw [show (k-2).succ=k-1 by omega] at h
  unfold rate
  rw [h]
  exact Nat.le_add_right _ _

theorem typical_clean (hu : Uniform H (t+2)) (hP : CorePair J k t a b)
    (hf : ¬copy J H) (ht : 1 ≤ t) (hk : t+2 ≤ k)
    {lo D : ℕ} (hlo : ∀ i, lo ≤ width c i) (hN : 0 < nV) (hn : nV ≤ 2*k*lo)
    (hGap : shortfall H c (t+2) ≤ D*nV^(t+1))
    (hFee : 4*(2*k)^(t+1)*pairFee k t D ≤ nV) :
    cleanWithin H (typical H c t) c := by
  intro E he x hx y hy heq
  by_contra hne
  let R := (2*k)^(t+1)
  let G := tr (univ : Finset V) c (t+2) \ H
  have h₀ := core_anchor_fee hu hP hf ht hk he (mem_inter.mp hx).1 (mem_inter.mp hy).1 hne heq hlo hGap hn
  have h₁ : nV^(t+1) ≤ R*lo^(t+1) := (Nat.pow_le_pow_left hn _).trans_eq (mul_pow _ _ _)
  have h₂ : 1 ≤ rate k t := Nat.choose_pos (by omega)
  have h₃ : 16*R*deg G {x} ≤ nV^(t+1) := (mem_filter.mp (mem_inter.mp hx).2).2
  have h₄ : 16*R*deg G {y} ≤ nV^(t+1) := (mem_filter.mp (mem_inter.mp hy).2).2
  have h₅ := Nat.mul_le_mul_right (nV^t) hFee
  rw [← pow_succ' nV t] at h₅
  change rate k t*lo^(t+1) ≤ deg G {x}+deg G {y}+pairFee k t D*nV^t at h₀
  have hpos := pow_pos hN (t+1)
  have h₆ := Nat.mul_le_mul_right (16*R*lo^(t+1)) h₂
  change 4*R*pairFee k t D*nV^t ≤ nV^(t+1) at h₅
  nlinarith only [Nat.mul_le_mul_left (16*R) h₀,h₁,h₃,h₄,h₅,h₆,hpos]

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {U : Finset V} {a : W}
variable {k t z Q : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

theorem recolor_sparse (hu : Uniform H (t+2)) (hJ : Uniform J (t+2))
    (hW : Fintype.card W=k+1) (hf : ¬copy J H) (ht : 1 ≤ t) (hk : t+2 ≤ k)
    (hA : deg J {a}≤1) (hU : cleanWithin H U c) (hz : 0 < z)
    (hD : 2*((univ \ U).card+reserve k (t+2)) ≤ z)
    (hSmall : 4*shortfall H c (t+2)*nV^(k-(t+2))*k.choose (t+1) ≤ z*nV^t*z^(k-(t+1)))
    (hMin : ∀ x, z*nV^t < deg H {x}) :
    ∃ f : V → Fin k, (∀ x ∈ U, f x=c x) ∧
      cleanWithin H U f ∧ ∀ x, (part (U ∩ friends H k (t+2) x) f (f x)).card < z := by
  have hS (x : V) : ∃ i, (part (U ∩ friends H k (t+2) x) c i).card < z := by
    apply sparse_class hu hJ hW hf ht hk hA hU
    let P := z^(k-(t+1))
    have hp : 0 < P := pow_pos hz _
    have h₁ := Nat.mul_lt_mul_of_pos_right (hMin x) hp
    have h₂ := Nat.mul_le_mul_right (nV^t*P) hD
    change 4*shortfall H c (t+2)*nV^(k-(t+2))*k.choose (t+1) ≤ z*nV^t*P at hSmall
    change shortfall H c (t+2)*nV^(k-(t+2))*k.choose (t+1)+
      ((univ \ U).card+reserve k (t+2))*nV^t*P < deg H {x}*P
    nlinarith only [h₁,h₂,hSmall,Nat.zero_le (z*nV^t*P)]
  choose p hp using hS
  let f (x : V) := if x ∈ U then c x else p x
  have hF (x : V) (hx : x ∈ U) : f x=c x := if_pos hx
  refine ⟨f,hF,?_,?_⟩
  · intro E he x hx y hy heq
    rw [hF x (mem_inter.mp hx).2,hF y (mem_inter.mp hy).2] at heq
    exact hU E he hx hy heq
  intro x
  have hEq (i : Fin k) : part (U ∩ friends H k (t+2) x) c i =
      part (U ∩ friends H k (t+2) x) f i := by
    ext y
    simp only [part_mem]
    exact and_congr_right (fun h => by rw [hF y (mem_inter.mp h).1])
  rw [← hEq]
  by_cases hx : x ∈ U
  · rw [hF x hx]
    have hh : part (U ∩ friends H k (t+2) x) c (c x)=∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hh,heq⟩ := part_mem.mp hy
      obtain ⟨hy,hy'⟩ := mem_inter.mp hh
      obtain ⟨hn,hr⟩ := friend_mem.mp hy'
      have hr' : 0 < deg H {x,y} := Nat.zero_le _ |>.trans_lt hr
      obtain ⟨E,he,he'⟩ := Faces.positive.mp hr'
      exact hn (hU E he (mem_inter.mpr ⟨he' (by simp),hy⟩) (mem_inter.mpr ⟨he' (by simp),hx⟩) heq)
    rwa [hh,card_empty]
  simpa only [f,if_neg hx] using hp x

theorem scale_representatives (ht : t+2 ≤ k) (hQ : 0 < Q) (hn : nV ≤ Q*z)
    (h : 4*Q^(k-t)*k.choose (t+1)*shortfall H c (t+2) ≤ nV^(t+2)) :
    4*shortfall H c (t+2)*nV^(k-(t+2))*k.choose (t+1) ≤ z*nV^t*z^(k-(t+1)) := by
  have h₁ := Nat.mul_le_mul_right (nV^(k-(t+2))) h
  rw [← pow_add,show t+2+(k-(t+2))=k by omega] at h₁
  have h₂ := Nat.mul_le_mul_right (nV^t) (Nat.pow_le_pow_left hn (k-t))
  rw [mul_pow,← pow_add,show k-t+t=k by omega] at h₂
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hQ (k-t))
  calc
    _ ≤ nV^k := by linarith only [h₁]
    _ ≤ _ := h₂.trans_eq (by
      rw [show k-t=(k-(t+1))+1 by omega,pow_succ]
      ring)

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {a b p : W}
variable {k t z L : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

def expBudget (k t : ℕ) :=
  8*(k-1).choose (t+1)*(t+1)+rate k t*(t+1)+8+4*(rate k t*(2*k)^k)

theorem div_lag (hk : 0 < k) (m i : ℕ) : m/k ≤ (m-i)/k+i := by
  have h := Nat.div_le_div_right (c:=k) (show m ≤ m-i+i*k by
    have := Nat.le_mul_of_pos_right i hk
    omega)
  rwa [Nat.mul_comm i k,Nat.add_mul_div_left _ _ hk] at h

theorem padded_widths (hz : 0 < z) (hk : 3 ≤ k) (hN : 8*k*z ≤ nV) :
    let lo := nV/k-z
    let hi := nV/k+1+z
    nV ≤ 2*k*lo ∧ hi ≤ nV := by
  let b := nV/k
  have h₀ : 4*(z+1)*k ≤ nV := by
    have h := Nat.mul_le_mul_right k (show 4*(z+1) ≤ 8*z by omega)
    linarith only [h,hN]
  have h₁ : 4*(z+1) ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr h₀
  have h₂ : nV < (b+1)*k := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (Nat.lt_succ_self _)
  have h₃ : b*k ≤ nV := Nat.div_mul_le_self _ _
  refine ⟨h₂.le.trans ?_,?_⟩
  · have h₄ := Nat.mul_le_mul_right k (show b+1 ≤ 2*(b-z) by omega)
    linarith only [h₄]
  exact (show b+1+z ≤ 2*b by omega).trans
    ((Nat.mul_le_mul_left b (show 2 ≤ k by omega)).trans h₃ |> fun h => by simpa only [mul_comm b 2] using h)

theorem debit_pair_fee (hR : reserve k (t+2) ≤ z) (hr : t+2 ≤ z) :
    pairFee k t (3*z) ≤ (2+4*(rate k t*(2*k)^k))*z := by
  have h := Nat.mul_le_mul_right (rate k t*(2*k)^k) (show 3*z+(t+2) ≤ 4*z by omega)
  unfold pairFee
  linarith only [h,hR]

theorem exp_local (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hA : deg J {p}≤1)
    (ht : 1 ≤ t) (hk : t+2 ≤ k) (hf : ¬copy J H) (hStrong : ¬Strong k H)
    (hN : 8*k*z ≤ nV) (hz : 0 < z) (hr : t+2 ≤ z)
    (hc : ∀ i j, width c i ≤ width c j+1)
    (hDist : dist H (tr univ c (t+2))+reserve k (t+2)*nV^(t+1) ≤ z*nV^(t+1))
    (hClean : cleanWithin H (typical H c t) c)
    (hBad : 2*((univ \ typical H c t).card+reserve k (t+2)) ≤ z)
    (hReps : 4*shortfall H c (t+2)*nV^(k-(t+2))*k.choose (t+1) ≤ z*nV^t*z^(k-(t+1)))
    (hEx : ∀ m, nV-2 ≤ m → ex (t+2) m (forbid J) ≤ turan k (t+2) m) :
    H.card+lead k t nV ≤ turan k (t+2) nV + expBudget k t*z*nV^t := by
  classical
  have hk₀ : 0 < k := by omega
  have hk₃ : 3 ≤ k := by omega
  have hN₀ : 2 ≤ nV := by
    have h := Nat.le_mul_of_pos_right (8*k) hz
    omega
  have hN₁ : 0 < nV := by omega
  have hR : (reserve k (t+2)) ≤ z := by change 2*((univ \ (typical H c t)).card+(reserve k (t+2))) ≤ z at hBad; omega
  have hHer (S : Finset V) : forbid J _ (DegreeCost.induced H S) := fun h => hf (copy_induced S h)
  have hC : (rate k t) ≤ ((k-1).choose (t+1)) := rate_le_coeff hk
  have h₁ : turan k (t+2) (nV-1)+((k-1).choose (t+1))*((nV-1)/k)^(t+1) ≤ turan k (t+2) nV := by
    simpa only [show nV-1+1=nV by omega,show t+1+1=t+2 by omega] using
      increment_low (n:=nV-1) hk₀ (r:=t+1) (by omega)
  change H.card+(rate k t)*(nV/k)^(t+1) ≤ turan k (t+2) nV + (expBudget k t)*z*nV^t
  by_cases hMin : ∀ x, z*nV^t < deg H {x}
  · obtain ⟨f,hf₁,hf₂,hf₃⟩ := recolor_sparse hu hP.uniform hP.card_ground hf ht hk hA hClean hz hBad hReps hMin
    let lo := nV/k-z
    let hi := nV/k+1+z
    have hB := padded_widths (V:=V) hz hk₃ hN
    have hlo (i : Fin k) : lo ≤ width f i := by
      have hh := (balanced_width hk₀ hc i).1
      have hh' := width_change (c:=f) (f:=c) (fun x hx => (hf₁ x hx).symm) i
      change 2*((univ \ (typical H c t)).card+(reserve k (t+2))) ≤ z at hBad
      change nV/k-z ≤ width f i
      omega
    have hhi (i : Fin k) : width f i ≤ hi := by
      have hh := (balanced_width hk₀ hc i).2
      have hh' := width_change hf₁ i
      change 2*((univ \ (typical H c t)).card+(reserve k (t+2))) ≤ z at hBad
      change width f i ≤ nV/k+1+z
      omega
    have hS : shortfall H f (t+2) ≤ (3*z)*nV^(t+1) := by
      have h := shortfall_bound (H:=H) (c:=f) ht
      have h' := dist_triangle H (tr univ c (t+2)) (tr univ f (t+2))
      have he := edit_cap c f (show 1 ≤ t+2 by omega)
      rw [show t+2-1=t+1 by omega] at he
      have hM : (moved c f).card ≤ z := (move_bound hf₁).trans (by change 2*((univ \ (typical H c t)).card+(reserve k (t+2))) ≤ z at hBad; omega)
      nlinarith only [h,h',he,hDist,Nat.mul_le_mul_right (2*nV^(t+1)) hM]
    have hExtra (x : V) : deg (H \ tr univ f (t+2)) {x} ≤ (3*z)*nV^t := by
      apply (extra_degree hu ht hf₂ x).trans
      apply Nat.mul_le_mul_right
      have h := hf₃ x
      change 2*((univ \ (typical H c t)).card+(reserve k (t+2))) ≤ z at hBad
      change (univ \ (typical H c t)).card+(part ((typical H c t) ∩ friends H k (t+2) x) f (f x)).card+(reserve k (t+2)) ≤ 3*z
      omega
    obtain ⟨E,hE,x,hx,y,hy,hne,hxy⟩ := same_color hStrong f
    have hCh := charged_degrees hu hP hf ht hk hE hx hy hne hxy hlo hhi hS hB.1 (hExtra x) (hExtra y)
    have hDel := DegreeCost.delete hu hHer ({x,y} : Finset V)
    rw [card_pair hne,sum_pair hne] at hDel
    have h₂ : turan k (t+2) (nV-2)+((k-1).choose (t+1))*((nV-2)/k)^(t+1) ≤ turan k (t+2) (nV-1) := by
      simpa only [show nV-2+1=nV-1 by omega,show t+1+1=t+2 by omega] using
        increment_low (n:=nV-2) hk₀ (r:=t+1) (by omega)
    have hMon : ((nV-2)/k)^(t+1) ≤ ((nV-1)/k)^(t+1) :=
      Nat.pow_le_pow_left (Nat.div_le_div_right (by omega)) _
    have hQ : hi ≤ (nV-2)/k+4*z := by
      have h := div_lag hk₀ nV 2
      change nV/k+1+z ≤ (nV-2)/k+4*z
      omega
    have hHa := pow_orbit (a:=hi) hN₁ hB.2 ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hQ t
    have hCa : (nV/k)^(t+1) ≤ lo^(t+1)+(t+1)*z*nV^t :=
      pow_orbit hN₁ (Nat.div_le_self _ _) ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
        (show nV/k ≤ lo+z by unfold lo; omega) t
    have hF := Nat.mul_le_mul_right (nV^t) (debit_pair_fee (k:=k) (t:=t) hR hr)
    have hOrd := hEx (nV-2) le_rfl
    unfold expBudget
    nlinarith only [hCh,hDel,h₁,h₂,hOrd,hF,Nat.mul_le_mul_left ((k-1).choose (t+1)) hMon,
      Nat.mul_le_mul_left (2*((k-1).choose (t+1))) hHa,Nat.mul_le_mul_left (rate k t) hCa]
  push Not at hMin
  obtain ⟨x,hx⟩ := hMin
  have hDel := DegreeCost.delete hu hHer ({x} : Finset V)
  rw [card_singleton,sum_singleton] at hDel
  have hCa := pow_orbit hN₁ (Nat.div_le_self nV k) ((Nat.div_le_self (nV-1) k).trans (Nat.sub_le _ _))
    (div_lag hk₀ nV 1) t
  have hOrd := hEx (nV-1) (by omega)
  have hCompare : z+(rate k t)*(t+1) ≤ (expBudget k t)*z := by
    have hW : 1+(rate k t)*(t+1) ≤ (expBudget k t) := by unfold expBudget; nlinarith only [Nat.zero_le (8*(k-1).choose (t+1)*(t+1)),Nat.zero_le (4*(rate k t*(2*k)^k))]
    have h := Nat.mul_le_mul_right z hW
    have h' := Nat.le_mul_of_pos_right ((rate k t)*(t+1)) hz
    nlinarith only [h,h']
  nlinarith only [hDel,hx,h₁,hOrd,Nat.mul_le_mul_left (rate k t) hCa,
    Nat.mul_le_mul_right (((nV-1)/k)^(t+1)) hC,Nat.mul_le_mul_right (nV^t) hCompare]

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension.Cycle
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {t : ℕ} {s : Fin 5 → ℕ} {w : Fin t → ℕ}
abbrev V (s : Fin 5 → ℕ) (w : Fin t → ℕ) := Template.Vertex s ⊕ Template.Vertex w
def next : Fin 5 → Fin 5 := ![1,2,3,4,0]
def near (i j : Fin 5) := next i=j ∨ next j=i
instance (i j : Fin 5) : Decidable (near i j) := by unfold near; infer_instance

theorem next_ne : ∀ i, i ≠ next i := by decide
theorem next_unique : ∀ i j, ({i,next i} : Finset (Fin 5)) = {j,next j} → i=j := by decide
theorem no_triangle : ∀ i j l, near i j → near j l → near l i → False := by decide
theorem two_colors : ∀ f : Fin 5 → Fin 2, ∃ i, f i=f (next i) := by decide

def left (s : Fin 5 → ℕ) (w : Fin t → ℕ) (i : Fin 5) : Fin (s i) ↪ V s w :=
  (Function.Embedding.sigmaMk (β:=fun j => Fin (s j)) i).trans Function.Embedding.inl
def right (s : Fin 5 → ℕ) (w : Fin t → ℕ) : Template.Vertex w ↪ V s w := Function.Embedding.inr

abbrev Ticket (s : Fin 5 → ℕ) (w : Fin t → ℕ) :=
  (i : Fin 5) × ((Fin (s i) × Fin (s (next i))) × ((j : Fin t) → Fin (w j)))

def rest (g : (j : Fin t) → Fin (w j)) : Finset (V s w) :=
  univ.map (⟨fun j => (right s w) ⟨j,g j⟩,fun _ _ h => congrArg Sigma.fst ((right s w).injective h)⟩)

theorem rest_mem {g : (j : Fin t) → Fin (w j)} {x : V s w} :
    x ∈ rest g ↔ ∃ j, x=right s w ⟨j,g j⟩ := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩
  exact mem_map.mpr ⟨j,mem_univ _,rfl⟩

def pack (b : Ticket s w) : Finset (V s w) :=
  insert ((left s w b.1) b.2.1.1) (insert ((left s w (next b.1)) b.2.1.2) (rest b.2.2))

def graph (s : Fin 5 → ℕ) (w : Fin t → ℕ) : Graph (V s w) := univ.image (@pack _ s w)
def tag (x : V s w) : Fin 5 ⊕ Fin t := x.map Sigma.fst Sigma.fst

theorem tag_pack (b : Ticket s w) :
    (pack b).image tag = insert (Sum.inl b.1) (insert (Sum.inl (next b.1)) (univ.map Function.Embedding.inr)) := by
  have h : (rest b.2.2 (s:=s)).image tag = univ.map Function.Embedding.inr := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨j,rfl⟩ := rest_mem.mp hu
      exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    intro hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact mem_image.mpr ⟨right s w ⟨j,b.2.2 j⟩,rest_mem.mpr ⟨j,rfl⟩,rfl⟩
  rw [pack,image_insert,image_insert,h]
  rfl

theorem tags_injective (b : Ticket s w) : Set.InjOn tag (pack b : Set (V s w)) := by
  intro x hx y hy h
  simp only [pack,mem_coe,mem_insert,rest_mem] at hx hy
  rcases hx with rfl|rfl|⟨j,rfl⟩ <;> rcases hy with rfl|rfl|⟨l,rfl⟩
  all_goals first | rfl | exact (next_ne _ (Sum.inl.inj h)).elim |
    exact (next_ne _ (Sum.inl.inj h).symm).elim | contradiction |
    obtain rfl : j=l := Sum.inr.inj h; rfl

theorem pack_inj : Function.Injective (@pack t s w) := by
  rintro ⟨i,⟨u,v⟩,f⟩ ⟨j,⟨x,y⟩,g⟩ h
  have hi : i=j := by
    apply next_unique
    ext l
    have he := congrArg (fun E : Finset (V s w) => Sum.inl l ∈ E.image tag) h
    simp [tag_pack] at he ⊢
    exact he
  subst j
  have hp := tags_injective (s:=s) (w:=w) (⟨i,⟨u,v⟩,f⟩ : Ticket s w)
  have hu : (left s w i u) = left s w i x := hp (by simp [pack])
    (by rw [h]; simp [pack]) rfl
  have hv : (left s w (next i) v) = left s w (next i) y := hp (by simp [pack])
    (by rw [h]; simp [pack]) rfl
  have hf : f=g := by
    funext j
    have he : right s w ⟨j,f j⟩=right s w ⟨j,g j⟩ := hp
      (by simp [pack,rest_mem])
      (by rw [h]; simp [pack,rest_mem]) rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((right s w).injective he)).2
  rw [(left s w i).injective hu,(left s w (next i)).injective hv,hf]

theorem graph_count (s : Fin 5 → ℕ) (w : Fin t → ℕ) :
    (graph s w).card = (∑ i, s i*s (next i))*(∏ j,w j) := by
  rw [graph,card_image_of_injective _ pack_inj,card_univ]
  simp only [Ticket,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi,sum_mul]

theorem uniform_graph (s : Fin 5 → ℕ) (w : Fin t → ℕ) : Uniform (graph s w) (t+2) := by
  intro E he
  obtain ⟨b,_,rfl⟩ := mem_image.mp he
  rw [← card_image_of_injOn (tags_injective b),tag_pack]
  rw [card_insert_of_notMem,card_insert_of_notMem,card_map,card_univ,Fintype.card_fin]
  · simp
  · simp [next_ne]

theorem pair_tags (b : Ticket s w) {x y : V s w} (hx : x ∈ pack b) (hy : y ∈ pack b)
    (hn : x ≠ y) : tag x ≠ tag y ∧ ∀ i j, tag x=Sum.inl i → tag y=Sum.inl j → near i j := by
  refine ⟨fun h => hn (tags_injective b hx hy h),?_⟩
  intro i j h₁ h₂
  have hi := mem_image_of_mem tag hx
  have hj := mem_image_of_mem tag hy
  rw [h₁,tag_pack] at hi
  rw [h₂,tag_pack] at hj
  simp only [mem_insert,Sum.inl.injEq,mem_map,Function.Embedding.inr_apply,reduceCtorEq,
    and_false,exists_false,or_false] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (hn (tags_injective b hx hy (h₁.trans h₂.symm))).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hn (tags_injective b hx hy (h₁.trans h₂.symm))).elim

theorem free_graph {W : Type} [DecidableEq W] [Fintype W] (J : Graph W)
    (hW : Fintype.card W=t+3) : forbid J _ (graph s w) := by
  intro h
  obtain ⟨S,hS,hC⟩ := covered_copy h
  have pairs (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hn : x ≠ y) :
      tag x ≠ tag y ∧ ∀ i j, tag x=Sum.inl i → tag y=Sum.inl j → near i j := by
    obtain ⟨E,hE,he,he'⟩ := hC x hx y hy hn
    obtain ⟨b,_,rfl⟩ := mem_image.mp hE
    exact pair_tags b he he' hn
  have hinj : Set.InjOn tag (S : Set (V s w)) := fun x hx y hy he => by
    by_contra hn
    exact (pairs x hx y hy hn).1 he
  let A := (S.image tag).filter (fun x => ∃ i : Fin 5, x=Sum.inl i)
  let B := (S.image tag).filter (fun x => ∃ j : Fin t, x=Sum.inr j)
  have hA : A.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
    obtain ⟨ha,ia,rfl⟩ := mem_filter.mp ha
    obtain ⟨hb,ib,rfl⟩ := mem_filter.mp hb
    obtain ⟨hc,ic,rfl⟩ := mem_filter.mp hc
    obtain ⟨x,hx,h₁⟩ := mem_image.mp ha
    obtain ⟨y,hy,h₂⟩ := mem_image.mp hb
    obtain ⟨z,hz,h₃⟩ := mem_image.mp hc
    have hne (u v : V s w) {i j : Fin 5} (hu : tag u=Sum.inl i) (hv : tag v=Sum.inl j)
        (hn : (Sum.inl i : Fin 5 ⊕ Fin t) ≠ Sum.inl j) : u ≠ v :=
      fun he => hn (hu.symm.trans ((congrArg tag he).trans hv))
    exact no_triangle _ _ _ ((pairs x hx y hy (hne x y h₁ h₂ hab)).2 _ _ h₁ h₂)
      ((pairs y hy z hz (hne y z h₂ h₃ hbc)).2 _ _ h₂ h₃)
      ((pairs z hz x hx (hne z x h₃ h₁ hac.symm)).2 _ _ h₃ h₁)
  have hB : B.card ≤ t := by
    have h := card_le_card (show B ⊆ univ.map (Function.Embedding.inr : Fin t ↪ Fin 5 ⊕ Fin t) from by
      intro x hx
      obtain ⟨j,rfl⟩ := (mem_filter.mp hx).2
      exact mem_map_of_mem _ (mem_univ _))
    rwa [card_map,card_univ,Fintype.card_fin] at h
  have hSub : S.image tag ⊆ A ∪ B := by
    intro x hx
    cases x with
    | inl i => exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨i,rfl⟩⟩)
    | inr j => exact mem_union_right _ (mem_filter.mpr ⟨hx,⟨j,rfl⟩⟩)
  have hTop := (card_le_card hSub).trans (card_union_le A B)
  rw [card_image_of_injOn hinj,hS,hW] at hTop
  omega

theorem noncolor_graph (hs : ∀ i, 0 < s i) (hw : ∀ j, 0 < w j) : ¬ Strong (t+2) (graph s w) := by
  rintro ⟨c,hc⟩
  let v (i : Fin 5) := left s w i ⟨0,hs i⟩
  let g (j : Fin t) : Fin (w j) := ⟨0,hw j⟩
  let L := rest (s:=s) g
  let G := L.image c
  have he (i) : insert (v i) (insert (v (next i)) L) ∈ graph s w :=
    mem_image.mpr ⟨⟨i,⟨⟨0,hs i⟩,⟨0,hs _⟩⟩,g⟩,mem_univ _,rfl⟩
  have hG : G.card=t := by
    rw [card_image_of_injOn ((hc _ (he 0)).mono (fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)))]
    simp [L,rest]
  have hv (i : Fin 5) : c (v i) ∈ (univ : Finset (Fin (t+2))) \ G := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hy
    obtain ⟨y,hy,heq⟩ := mem_image.mp hy
    have h := hc _ (he i) (show y ∈ insert (v i) (insert (v (next i)) L) by simp [hy])
      (show v i ∈ insert (v i) (insert (v (next i)) L) by simp) heq
    obtain ⟨j,rfl⟩ := rest_mem.mp hy
    contradiction
  have hCard : Fintype.card ↥((univ : Finset (Fin (t+2))) \ G)=2 := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hG]
    omega
  let e := Fintype.equivFinOfCardEq hCard
  obtain ⟨i,hi⟩ := two_colors (fun i => e ⟨c (v i),hv i⟩)
  have h := hc _ (he i) (show v i ∈ insert (v i) (insert (v (next i)) L) by simp)
    (show v (next i) ∈ insert (v i) (insert (v (next i)) L) by simp)
    (congrArg Subtype.val (e.injective hi))
  exact next_ne i (congrArg tag h |> Sum.inl.inj)

end GeneralExtension.Cycle
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {t n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem diagonal_lower_all (J : Graph W) (hW : Fintype.card W=t+3) (ht : 1 ≤ t)
    (hn : 2*(t+2)+1 ≤ n) :
    turan (t+2) (t+2) (n-1) ≤ ex (t+2) n (restrictedCopy J) := by
  let w := sizes (t+2) (n-1)
  let a := w 0
  let b := w 1
  let s : Fin 5 → ℕ := ![a-1,b-1,1,1,1]
  let c (i : Fin t) := w i.succ.succ
  have hw (i : Fin (t+2)) : 2 ≤ w i := ((Nat.le_div_iff_mul_le (by omega : 0 < t+2)).mpr
    (show 2*(t+2) ≤ n-1 by omega)).trans (Nat.le_add_right _ _)
  have ha : 2 ≤ a := hw _
  have hb : 2 ≤ b := hw _
  have hS : ∀ i, 0 < s i := by intro i; fin_cases i <;> simp [s] <;> omega
  have hSize : Fintype.card (Cycle.V s c)=n := by
    rw [Fintype.card_sum,Template.vertex_count,Template.vertex_count]
    have h₀ : ∑ i, s i = a+b+1 := by
      simp [s,Fin.sum_univ_succ]
      omega
    have h := sizes_sum (t+2) (n-1) (by omega : 0<t+2)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
    have h' : a+(b+∑ i,c i)=n-1 := h
    rw [h₀]
    omega
  have hCount : (Cycle.graph s c).card = (a*b+1)*(∏ i,c i) := by
    rw [Cycle.graph_count]
    congr 1
    simp only [s,Cycle.next,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ]
    have h₀ : (a-1)+1=a := by omega
    have h₁ : (b-1)+1=b := by omega
    change (a-1)*(b-1)+((b-1)*1+(1*1+(1*1+(1*(a-1)+0))))=a*b+1
    calc
      _ = ((a-1)+1)*((b-1)+1)+1 := by ring
      _ = _ := by rw [h₀,h₁]
  have hl : (Cycle.graph s c).card ≤ ex (t+2) n (restrictedCopy J) := by
    apply Realized.bound
    refine ⟨_,inferInstance,inferInstance,_,hSize,Cycle.uniform_graph s c,⟨?_,Cycle.free_graph J hW⟩,rfl⟩
    rw [hW,show t+3-1=t+2 by omega]
    exact Cycle.noncolor_graph hS (fun i => (by decide : 0<2).trans_le (hw _))
  apply le_trans _ hl
  rw [hCount,turan,top_product,Fin.prod_univ_succ,Fin.prod_univ_succ]
  change a*(b*∏ i,c i) ≤ (a*b+1)*(∏ i,c i)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem loss_upper_on (J : Graph W) (hW : Fintype.card W=t+3) (ht : 1 ≤ t)
    (hn : 2*(t+2)+1 ≤ n) :
    turan (t+2) (t+2) n ≤ ex (t+2) n (restrictedCopy J) + lead (t+2) t n + (t+1)*n^t := by
  have h := increment (show 0<t+2 by omega) (show t+2≤n by omega) (show 1≤t+1 by omega)
  have hl := diagonal_lower_all J hW ht hn
  have hm : n/(t+2)+1 ≤ n := by
    have h := (Nat.div_lt_iff_lt_mul (show 0<t+2 by omega)).mpr (show n<n*(t+2) from by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<t+2 by omega) (show 0<n by omega))
    omega
  have hp := pow_orbit (show 0<n by omega) hm (Nat.div_le_self n _) (Nat.le_refl (n/(t+2)+1)) t
  have he : (t+2-1).choose (t+1)=1 := by simp [show t+2-1=t+1 by omega]
  have he' : rate (t+2) t=1 := by simp [rate]
  rw [he,one_mul] at h
  rw [lead,he',one_mul]
  linarith only [h,hl,hp]

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {a b p : W}
variable {k t z L : ℕ} {c : V → Fin k}

def TuranEventually (J : Graph W) (k t : ℕ) :=
  ∃ N, ∀ n ≥ N, ex (t+2) n (forbid J) = turan k (t+2) n

theorem exp_loss_lower (hP : CorePair J k t a b) (hA : deg J {p} ≤ 1)
    (ht : 1 ≤ t) (hk : t+2 ≤ k)
    (hOrd : TuranEventually J k t) (hSt : Stable (forbid J) k t) :
    ∀ M : ℕ, 0 < M → ∃ N, ∀ n ≥ N,
      M*(ex (t+2) n (restrictedCopy J)+lead k t n) ≤ M*turan k (t+2) n+n^(t+1) := by
  classical
  intro M hM
  let R := reserve k (t+2)
  let P := (2*k)^(t+1)
  let F := rate k t*(2*k)^k
  let L := (8*k + M*expBudget k t + 4*P*(2+4*F) + 1)
  let B := 4*(2*L)^(k-t)*k.choose (t+1)
  let U := 8*L*16*P*(t+2)
  let Z := U+2*B+4*L+1
  have hL : 0 < L := by unfold L; omega
  obtain ⟨N₀,hOrd⟩ := hOrd
  obtain ⟨D,N₁,hD,hSt⟩ := hSt Z (by unfold Z; omega)
  refine ⟨N₀+2+N₁+L*(4*R+t+4)+2*B*R+D*rate k t,?_⟩
  intro n hN
  suffices h : M * ex (t+2) n (restrictedCopy J) ≤ M*turan k (t+2) n+n^(t+1)-M*lead k t n by
    have h₀ : lead k t n ≤ turan k (t+2) n := by
      have hkL : k ≤ L := by unfold L; omega
      have hLn : L ≤ n := (Nat.le_mul_of_pos_right _ (show 0<4*R+t+4 by omega)).trans (by omega)
      have hn' : 0 < n/k := Nat.div_pos (hkL.trans hLn) (by omega)
      have hl := elem_low (U:=univ) (s:=sizes k n) (m:=n/k) (fun _ _ => Nat.le_add_right _ _) (t+2)
      rw [card_univ,Fintype.card_fin,pow_succ] at hl
      have hC : rate k t ≤ k.choose (t+2)*(n/k) := by
        have h₁ := rate_le_coeff hk
        have h₂ := Nat.choose_succ_succ (k-1) (t+1)
        rw [show (k-1).succ=k by omega] at h₂
        have h₃ : (k-1).choose (t+1) ≤ k.choose (t+2) := by rw [h₂]; exact Nat.le_add_right _ _
        exact (h₁.trans h₃).trans (Nat.le_mul_of_pos_right _ hn')
      unfold lead turan
      nlinarith only [hl,Nat.mul_le_mul_right ((n/k)^(t+1)) hC]
    have h₁ := Nat.mul_le_mul_left M h₀
    rw [Nat.mul_add]
    omega
  apply Faces.upper
  intro V _ _ H hV hu hf
  let nV := Fintype.card V
  change nV=n at hV
  rw [← hV] at hN ⊢
  have hN₀ : N₀ ≤ nV-2 := by omega
  have hN₁ : N₁ ≤ nV := by omega
  have hN₂ : L*(4*R+t+4) ≤ nV := by omega
  have hN₃ : 2*B*R ≤ nV := by omega
  have hN₄ : D*rate k t ≤ nV := by omega
  let z := nV/L
  have hz₁ : 4*R+t+4 ≤ z := (Nat.le_div_iff_mul_le hL).mpr (by rw [mul_comm]; exact hN₂)
  have hz : 0 < z := by omega
  have hn₀ : 0 < nV := lt_of_lt_of_le (by positivity : 0 < L*(4*R+t+4)) hN₂
  have hn₁ : L*z ≤ nV := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hn₂ : nV ≤ (2*L)*z := by
    have h := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self z)
    have h' := Nat.mul_le_mul_right L (show z+1 ≤ 2*z by omega)
    nlinarith only [h,h']
  by_cases hLow : H.card+lead k t nV ≤ turan k (t+2) nV
  · have h := Nat.mul_le_mul_left M hLow
    rw [Nat.mul_add] at h
    omega
  have hLess : turan k (t+2) nV ≤ H.card+lead k t nV := Nat.le_of_lt (Nat.lt_of_not_ge hLow)
  have hSt' : D*turan k (t+2) nV ≤ D*H.card+nV^(t+2) := by
    have h₁ := Nat.mul_le_mul_left D hLess
    have h₂ := Nat.mul_le_mul_right (nV^(t+1)) hN₄
    have h₃ := Nat.pow_le_pow_left (Nat.div_le_self nV k) (t+1)
    have h₄ := Nat.mul_le_mul_left (D*rate k t) h₃
    unfold lead at h₁
    rw [← pow_succ',show t+1+1=t+2 by omega] at h₂
    nlinarith only [h₁,h₂,h₄]
  obtain ⟨G,⟨c,rfl,hc⟩,hDist⟩ := hSt V H hN₁ hu hf.2 hSt'
  let T := tr (univ : Finset V) c (t+2)
  let d := dist H T
  change Z*d ≤ nV^(t+2) at hDist
  have hzD : 2*d ≤ z*nV^(t+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*L by positivity)
    have h₁ := Nat.mul_le_mul_right d (show 4*L ≤ Z by unfold Z; omega)
    have h₂ := Nat.mul_le_mul_right (nV^(t+1)) hn₂
    rw [← pow_succ',show t+1+1=t+2 by omega] at h₂
    nlinarith only [h₁,h₂,hDist]
  have hzDist : d+R*nV^(t+1) ≤ z*nV^(t+1) := by
    have h := Nat.mul_le_mul_right (nV^(t+1)) (show 2*R ≤ z by omega)
    nlinarith only [hzD,h]
  have hGap := shortfall_bound (H:=H) (c:=c) ht
  have hBad : 2*((univ \ typical H c t).card+R) ≤ z := by
    have h₀ := Nat.mul_le_mul_left U (show (T \ H).card ≤ d by unfold d dist; omega)
    have h₁ := Nat.mul_le_mul_right d (show U ≤ Z by unfold Z; omega)
    have h₂ : U*(T \ H).card ≤ nV^(t+2) := by linarith only [h₀,h₁,hDist]
    have h₃ := typical_size (H:=H) (c:=c) hn₀ L h₂
    have h₄ : 4*(univ \ typical H c t).card ≤ z := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2*L by positivity)
      nlinarith only [h₃,hn₂]
    omega
  have hReps : 4*shortfall H c (t+2)*nV^(k-(t+2))*k.choose (t+1) ≤ z*nV^t*z^(k-(t+1)) := by
    apply scale_representatives hk (show 0<2*L by positivity) hn₂
    have h₁ := Nat.mul_le_mul_right d (show 2*B ≤ Z by unfold Z; omega)
    have h₂ := Nat.mul_le_mul_right (nV^(t+1)) hN₃
    rw [← pow_succ',show t+1+1=t+2 by omega] at h₂
    change B*shortfall H c (t+2) ≤ nV^(t+2)
    change shortfall H c (t+2) ≤ d+R*nV^(t+1) at hGap
    have h₃ := Nat.mul_le_mul_left (2*B) hGap
    nlinarith only [h₁,h₂,h₃,hDist]
  have hPad : 8*k*z ≤ nV := (Nat.mul_le_mul_right _ (by unfold L; omega)).trans hn₁
  have hClean : cleanWithin H (typical H c t) c := by
    apply typical_clean hu hP hf.2 ht hk (D:=z) (lo:=nV/k)
      (fun i => (balanced_width (by omega) hc i).1) hn₀
    · exact (padded_widths (V:=V) hz (by omega) hPad).1.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · exact hGap.trans hzDist
    have hFee : pairFee k t z ≤ (2+4*F)*z := by
      apply (show pairFee k t z ≤ pairFee k t (3*z) from by
        unfold pairFee
        gcongr
        omega).trans
      exact debit_pair_fee (by omega : R ≤ z) (by omega)
    have hCap := Nat.mul_le_mul_right z (show 4*P*(2+4*F) ≤ L by unfold L; omega)
    rw [mul_assoc] at hCap
    exact (Nat.mul_le_mul_left _ hFee).trans (hCap.trans hn₁)
  have hStrong : ¬Strong k H := by
    have hs : ¬Strong (Fintype.card W-1) H := hf.1
    rwa [hP.card_ground,show k+1-1=k by omega] at hs
  have hLocal := exp_local hu hP hA ht hk hf.2 hStrong hPad hz (by omega) hc hzDist hClean hBad hReps
    (fun m hm => (hOrd m (hN₀.trans hm)).le)
  have hScale : M*expBudget k t*z ≤ nV := by
    exact (Nat.mul_le_mul_right _ (show M*expBudget k t ≤ L by unfold L; omega)).trans hn₁
  have h₁ := Nat.mul_le_mul_left M hLocal
  have h₂ := Nat.mul_le_mul_right (nV^t) hScale
  rw [← pow_succ'] at h₂
  have hh : M*H.card+M*lead k t nV ≤ M*turan k (t+2) nV+nV^(t+1) := by nlinarith only [h₁,h₂]
  omega

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {W : Type} [Fintype W] [DecidableEq W]
variable {J : Graph W} {a b p : W} {k t n : ℕ}

theorem restricted_below (J : Graph W) (r n : ℕ) :
    ex r n (restrictedCopy J) ≤ ex r n (forbid J) := by
  rw [← one_mul (ex r n (restrictedCopy J))]
  apply Faces.upper
  intro V hF hD H hV hu hp
  rw [one_mul]
  exact Realized.bound ⟨V,hF,hD,H,hV,hu,hp.2,rfl⟩

theorem exp_loss_upper (hW : Fintype.card W=k+1) (ht : 1 ≤ t) (hk : t+2 ≤ k)
    (hn : 2*k+1 ≤ n) :
    turan k (t+2) n ≤ ex (t+2) n (restrictedCopy J)+lead k t n+
      (smallError k t+(t+1))*n^t := by
  rcases eq_or_lt_of_le hk with he|he
  · subst k
    exact (loss_upper_on J (by omega) ht hn).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _)
  have hk' : k-2+2=k := by omega
  have hW' : Fintype.card W=k-2+3 := by omega
  have hh := loss_upper_off (J:=J) hW' ht (show t<k-2 by omega) (by simpa only [hk'] using hn)
  rw [hk'] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)

theorem leading_loss (hP : CorePair J k t a b) (hA : deg J {p} ≤ 1)
    (ht : 1 ≤ t) (hk : t+2 ≤ k)
    (hOrd : TuranEventually J k t) (hSt : Stable (forbid J) k t) :
    ∀ M : ℕ, 0 < M → ∃ N, ∀ n ≥ N,
      let d := ex (t+2) n (forbid J) - ex (t+2) n (restrictedCopy J)
      M*d ≤ M*lead k t n+n^(t+1) ∧ M*lead k t n ≤ M*d+n^(t+1) := by
  intro M hM
  obtain ⟨A,hA'⟩ := exp_loss_lower hP hA ht hk hOrd hSt M hM
  obtain ⟨B,hB⟩ := hOrd
  let E := smallError k t+(t+1)
  refine ⟨A+B+2*k+1+M*E,?_⟩
  intro n hn
  let d := ex (t+2) n (forbid J)-ex (t+2) n (restrictedCopy J)
  have hd : ex (t+2) n (restrictedCopy J)+d=turan k (t+2) n := by
    unfold d
    rw [Nat.add_sub_of_le (restricted_below J _ _),hB n (by omega)]
  have hdM := congrArg (M*·) hd
  dsimp only at hdM
  rw [Nat.mul_add] at hdM
  have hp := hA' n (by omega)
  rw [Nat.mul_add] at hp
  have hq := exp_loss_upper (J:=J) hP.card_ground ht hk (show 2*k+1 ≤ n by omega)
  have hq' := Nat.mul_le_mul_left M (show turan k (t+2) n ≤
    ex (t+2) n (restrictedCopy J)+lead k t n+E*n^t from hq)
  rw [Nat.mul_add,Nat.mul_add] at hq'
  have hE := Nat.mul_le_mul_right (n^t) (show M*E ≤ n by omega)
  rw [← pow_succ'] at hE
  change M*d ≤ M*lead k t n+n^(t+1) ∧ M*lead k t n ≤ M*d+n^(t+1)
  exact ⟨by nlinarith only [hq',hE,hdM],by omega⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {W : Type} [Fintype W] [DecidableEq W]
variable {J : Graph W} {a b p : W} {k t : ℕ}

/-- The coefficient in the ordinary-minus-restricted deficit after scaling by the
real power (n/k)^(t+1), expressed with natural-number inequalities. -/
theorem leading_loss_scaled (hP : CorePair J k t a b) (hA : deg J {p} ≤ 1)
    (ht : 1 ≤ t) (hk : t+2 ≤ k)
    (hOrd : TuranEventually J k t) (hSt : Stable (forbid J) k t) :
    ∀ M : ℕ, 0 < M → ∃ N, ∀ n ≥ N,
      let d := ex (t+2) n (forbid J) - ex (t+2) n (restrictedCopy J)
      M*(k^(t+1)*d) ≤ M*rate k t*n^(t+1)+n^(t+1) ∧
      M*rate k t*n^(t+1) ≤ M*(k^(t+1)*d)+n^(t+1) := by
  intro M hM
  let K := k^(t+1)
  let C := rate k t
  let E := C*(t+1)*k
  obtain ⟨A,hA'⟩ := leading_loss hP hA ht hk hOrd hSt (2*M*K)
    (Nat.mul_pos (by omega) (pow_pos (by omega : 0<k) _))
  refine ⟨A+2*M*E+1,?_⟩
  intro n hn
  let d := ex (t+2) n (forbid J)-ex (t+2) n (restrictedCopy J)
  have hn' : 0 < n := by omega
  have hlo : k*(n/k) ≤ n := Nat.mul_div_le _ _
  have hhi : n ≤ k*(n/k)+k := by
    have := Nat.div_add_mod n k
    have := Nat.mod_lt n (by omega : 0 < k)
    omega
  have h₁ := Nat.mul_le_mul_left (2*M*C) (Nat.pow_le_pow_left hlo (t+1))
  have h₂ := Nat.mul_le_mul_left (2*M*C) (pow_orbit hn' le_rfl hlo hhi t)
  rw [mul_pow] at h₁ h₂
  change 2*M*C*(K*(n/k)^(t+1)) ≤ 2*M*C*n^(t+1) at h₁
  change 2*M*C*n^(t+1) ≤ 2*M*C*(K*(n/k)^(t+1)+(t+1)*k*n^t) at h₂
  have h₃ := Nat.mul_le_mul_right (n^t) (show 2*M*E ≤ n by omega)
  rw [← pow_succ'] at h₃
  have ⟨hu,hl⟩ := hA' n (by omega)
  change 2*M*K*d ≤ 2*M*K*(C*(n/k)^(t+1))+n^(t+1) at hu
  change 2*M*K*(C*(n/k)^(t+1)) ≤ 2*M*K*d+n^(t+1) at hl
  change M*(K*d) ≤ M*C*n^(t+1)+n^(t+1) ∧ M*C*n^(t+1) ≤ M*(K*d)+n^(t+1)
  unfold E at h₃
  exact ⟨by nlinarith only [hu,h₁,Nat.zero_le (n^(t+1))],by nlinarith only [hl,h₂,h₃]⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {W : Type} [Fintype W] [DecidableEq W]
variable {J : Graph W} {p t n : ℕ}

theorem linear_candidate_lower (w : Fin (p+2) → ℕ) (l r : Fin (p+2))
    (hJ : linearCore J) (hW : Fintype.card W=p+3)
    (ht : 1 ≤ t) (hp : t < p) (hne : l ≠ r) (hw : ∀ i, 2 ≤ w i)
    (hn : (∑ i,w i)+1=n) {Reps₁ Reps₂ : Finset (Fin (p+2))}
    (hR₁ : Reps₁ ⊆ Balance.sides l r) (h₁ : Reps₁.card=1)
    (hR₂ : Reps₂ ⊆ Balance.sides l r) (h₂ : Reps₂.card=t) :
    Balance.main w (Balance.sides l r) t +
      Balance.reward 1 t (w r) (w l) (Balance.sides l r) w Reps₁ Reps₂ ∅ ≤
      ex (t+2) n (restrictedCopy J) := by
  let q := grid w l r hne hw (t:=t) (by rw [Fintype.card_fin]; omega) ht
  have hv : Fintype.card (People w)=n := by simp [People,Fintype.card_sigma,hn]
  have he : q.weights=w := funext fun i => label_count w l i
  have hW' : Fintype.card W=Fintype.card (Fin (p+2))+1 := by rw [Fintype.card_fin,hW]
  obtain ⟨S,hS,hS'⟩ := q.prescribed Reps₁ hR₁ h₁
  obtain ⟨T,hT,hT'⟩ := q.prescribed Reps₂ hR₂ h₂
  have h₃ := deleted_pair_all (J:=J) q hW'
  have h₄ := common_linear q hJ hW' hS
  have h₅ := meet_fixed_linear q hJ hW' hT
  rw [q.delta_count hS,hS'] at h₄
  rw [q.delta_count hT,hT'] at h₅
  have hA : q.A.card=w l := congrFun he l
  have hB : q.B.card=w r := congrFun he r
  rw [q.count_base,q.count_P,q.count_P,he,hv] at h₃
  rw [q.count_base,q.count_P,hA,hB,he,hv,add_comm (w l) (w r)] at h₄
  rw [q.count_base,q.count_P,hA,hB,he,hv] at h₅
  unfold Balance.main Balance.reward Balance.extra dropCost
  simp only [show ¬ (1:ℕ)=0 by decide,if_false]
  change elementary univ w (t+2)+elementary q.labels w (t+1)+_ ≤ _
  have hLabels : q.labels=Balance.sides l r := rfl
  rw [hLabels] at h₃ h₄ h₅ ⊢
  omega

theorem linear_formula_lower (hJ : linearCore J) (hW : Fintype.card W=p+3)
    (ht : 1 ≤ t) (hp : t < p) (hn : 2*(p+2)+1 ≤ n) :
    Balance.answer p t 1 (n-1) ≤ ex (t+2) n (restrictedCopy J) := by
  let w := sizes (p+2) (n-1)
  have h : 2 ≤ (n-1)/(p+2) := (Nat.le_div_iff_mul_le (by omega : 0 < p+2)).mpr (by omega)
  have hw (i : Fin (p+2)) : 2 ≤ w i := h.trans (Nat.le_add_right _ _)
  have hs : (∑ i,w i)+1=n := by rw [sizes_sum _ _ (by omega)]; omega
  have hEq : Balance.sides (1 : Fin (p+2)) 0 = others p := by
    unfold Balance.sides others
    rw [erase_right_comm]
  have hSub (j : ℕ) : chosen (p+2) j ⊆ Balance.sides 1 0 := by rw [hEq]; exact chosen_sub
  have h := linear_candidate_lower w 1 0 hJ hW ht hp (Balance.zero_one p).symm hw hs
    (hSub 1) (chosen_card (by omega)) (hSub t) (chosen_card (by omega))
  rw [hEq] at h
  exact h

end GeneralExtension
end


section
open Finset Turan Faces QLayer ManyParts
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {K : Graph W} {k r p t n : ℕ}
variable {J : Graph (Fin (p+3))}

theorem occurs_of_copy (hu : Uniform H r) (hr : 3≤r) (hJ : linearCore J) (h : copy J H) :
    ManyParts.Core.occurs J H := by
  have hW : Fintype.card (Fin (p+3))=p+2+1 := Fintype.card_fin _
  obtain ⟨S,F,g,hF,hg,hCore,hComplete⟩ := full_linear_witness h hJ hW
  have hEq : F.filter (· ⊆ S)=J.image (·.map g) := by
    ext E
    constructor
    · intro he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      exact hComplete E he hs (by rw [hu _ (hF.sub he)]; exact hr)
    intro he
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨hCore _ hQ,hg ▸ map_subset_map.mpr (subset_univ _)⟩
  have hCount : (F.filter (· ⊆ S)).card=J.card := by
    rw [hEq,card_image_of_injective _ (map_injective g)]
  exact ⟨S,F,g,hCount ▸ hF,hg,hCore⟩

theorem copy_of_occurs (h : ManyParts.Core.occurs J H) : copy J H := by
  classical
  obtain ⟨S,F,g,hF,hg,hCore⟩ := h
  change Ground g=S at hg
  have hEq : J.image (·.map g)=F.filter (· ⊆ S) := by
    apply eq_of_subset_of_card_le
    · intro E he
      obtain ⟨T,ht,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨hCore _ ht,hg ▸ map_subset_map.mpr (subset_univ _)⟩
    rw [card_image_of_injective _ (map_injective g),hF.number]
  have hCover (P : Finset (Fin (p+3))) (hp : P ∈ pairsToFill J) :
      ∃ E ∈ F, E ∩ Ground g = P.map g := by
    obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp (all_mem.mp (mem_filter.mp hp).1)
    have ha : g a ∈ S := hg ▸ mem_map_of_mem g (mem_univ _)
    have hb : g b ∈ S := hg ▸ mem_map_of_mem g (mem_univ _)
    obtain ⟨E,hE,hea,heb⟩ := hF.covered _ ha _ hb (g.injective.ne hn)
    have hsub : ({a,b} : Finset (Fin (p+3))).map g ⊆ E ∩ S := by
      rw [map_insert,map_singleton]
      exact insert_subset (mem_inter.mpr ⟨hea,ha⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨heb,hb⟩))
    have hsize : (E ∩ S).card=2 := by
      rcases hF.shape E hE with hh|hh
      · obtain ⟨Q,hQ,hq⟩ := mem_image.mp (hEq.symm ▸ mem_filter.mpr ⟨hE,hh⟩)
        have hbad : ({a,b} : Finset (Fin (p+3))) ⊆ Q :=
          map_subset_map.mp (hq.symm ▸ hsub.trans inter_subset_left)
        exact ((mem_filter.mp hp).2 Q hQ hbad).elim
      exact hh
    rw [hg]
    exact ⟨E,hE,(eq_of_subset_of_card_le hsub (by rw [hsize,card_map,card_pair hn])).symm⟩
  let f (P : Finset (Fin (p+3))) := if hp : P ∈ pairsToFill J then Classical.choose (hCover P hp) else ∅
  have hf {P} (hp : P ∈ pairsToFill J) : f P ∈ F ∧ f P ∩ Ground g=P.map g := by
    rw [show f P=Classical.choose (hCover P hp) from dif_pos hp]
    exact Classical.choose_spec (hCover P hp)
  refine ⟨g,fun E he => hF.sub (hCore E he),f,fun P hp => ⟨hF.sub (hf hp).1,(hf hp).2⟩,?_⟩
  intro P hp Q hQ hne
  have hd : f P ≠ f Q := by
    intro h
    have he := (hf hp).2.symm.trans ((congrArg (· ∩ Ground g) h).trans (hf hQ).2)
    exact hne (map_injective g he)
  rw [hg]
  exact hF.privatePts _ (hf hp).1 _ (hf hQ).1 hd

theorem linear_problem_eq (hr : 3≤r) (hJ : linearCore J) :
    ex r n (restrictedCopy J) = ex r n (ManyParts.Core.problem J) := by
  apply le_antisymm
  · rw [← one_mul (ex r n (restrictedCopy J))]
    apply Faces.upper
    intro V hF hD H hV hu hp
    rw [one_mul]
    have hS : ¬Strong (p+2) H := by
      have h := hp.1
      change ¬Strong (Fintype.card (Fin (p+3))-1) H at h
      rwa [Fintype.card_fin,show p+3-1=p+2 by omega] at h
    exact Realized.bound ⟨V,hF,hD,H,hV,hu,⟨hS,fun he => hp.2 (copy_of_occurs he)⟩,rfl⟩
  rw [← one_mul (ex r n (ManyParts.Core.problem J))]
  apply Faces.upper
  intro V hF hD H hV hu hp
  rw [one_mul]
  have hS : ¬Strong (Fintype.card (Fin (p+3))-1) H := by
    rw [Fintype.card_fin,show p+3-1=p+2 by omega]
    exact hp.1
  exact Realized.bound ⟨V,hF,hD,H,hV,hu,⟨hS,fun he => hp.2 (occurs_of_copy hu hr hJ he)⟩,rfl⟩

theorem singleton_in_small_core (hu : Uniform K r) (hK : linearCore K)
    (hNonempty : K.Nonempty) (hSize : Fintype.card W+1<2*r) :
    K.card=1 := by
  suffices h : K.card≤1 by have := card_pos.mpr hNonempty; omega
  apply card_le_one.mpr
  intro E hE F hF
  by_contra hne
  have h₁ := hK E hE F hF hne
  have h₂ := card_union_add_card_inter E F
  rw [hu _ hE,hu _ hF] at h₂
  have h₃ := card_le_univ (E ∪ F)
  omega

theorem exact_linear_small (hu : Uniform J (t+2)) (hJ : linearCore J)
    (hNonempty : J.Nonempty) (hSize : p<2*t)
    (ht : 1≤t) (hp : t≤p) (hn : (if p=t then fanStart t else fanOffStart p t) ≤ n) :
    ex (t+2) n (restrictedCopy J) =
      if p=t then turan (t+2) (t+2) (n-1)+diagonalAdd t (n-1)
      else Balance.answer p t 1 (n-1) := by
  rw [linear_problem_eq (by omega) hJ]
  have hCard := singleton_in_small_core hu hJ hNonempty (by rw [Fintype.card_fin]; omega)
  exact ManyParts.Core.single_exexact hu hCard ht hp hn

end GeneralExtension
end

#check GeneralExtension.core_anchor_fee
#check GeneralExtension.scarce_core_link
#check GeneralExtension.sparse_class
#check GeneralExtension.exp_local
#check GeneralExtension.exp_loss_lower
#check GeneralExtension.exp_loss_upper
#check GeneralExtension.leading_loss
#check GeneralExtension.leading_loss_scaled
#check GeneralExtension.linear_candidate_lower
#check GeneralExtension.linear_formula_lower
#check GeneralExtension.common_linear
#check GeneralExtension.meet_fixed_linear
#check GeneralExtension.diagonal_lower_all
#check GeneralExtension.linear_problem_eq
#check GeneralExtension.exact_linear_small

#print axioms GeneralExtension.splitFinset_left
#print axioms GeneralExtension.maps_finset
#print axioms GeneralExtension.fibers_same
#print axioms GeneralExtension.assignment_count
#print axioms GeneralExtension.avoid_two_families
#print axioms GeneralExtension.two_link_charge
#print axioms GeneralExtension.other_mem
#print axioms GeneralExtension.pin_a
#print axioms GeneralExtension.pin_b
#print axioms GeneralExtension.pin_rest
#print axioms GeneralExtension.pin_injective
#print axioms GeneralExtension.pin_map
#print axioms GeneralExtension.links_size
#print axioms GeneralExtension.links_uniform
#print axioms GeneralExtension.panel_core_charge
#print axioms GeneralExtension.missing_in_risk
#print axioms GeneralExtension.core_representative_charge
#print axioms GeneralExtension.core_sum_charges
#print axioms GeneralExtension.core_anchor_fee
#print axioms GeneralExtension.small_inter
#print axioms GeneralExtension.full_linear_witness
#print axioms GeneralExtension.linear_witness
#print axioms GeneralExtension.build_linear
#print axioms GeneralExtension.wing_linear
#print axioms GeneralExtension.common_linear
#print axioms GeneralExtension.meet_fixed_linear
#print axioms GeneralExtension.pin_one_core
#print axioms GeneralExtension.scarce_core_link
#print axioms GeneralExtension.reps_extend
#print axioms GeneralExtension.complete_link_reps
#print axioms GeneralExtension.increment_low
#print axioms GeneralExtension.copy_induced
#print axioms GeneralExtension.link_uniform
#print axioms GeneralExtension.link_full_subset
#print axioms GeneralExtension.sparse_class
#print axioms GeneralExtension.template_degree
#print axioms GeneralExtension.degree_compare
#print axioms GeneralExtension.extra_degree
#print axioms GeneralExtension.charged_degrees
#print axioms GeneralExtension.balanced_width
#print axioms GeneralExtension.width_change
#print axioms GeneralExtension.move_bound
#print axioms GeneralExtension.shortfall_bound
#print axioms GeneralExtension.vertex_degree_sum
#print axioms GeneralExtension.typical_size
#print axioms GeneralExtension.rate_le_coeff
#print axioms GeneralExtension.typical_clean
#print axioms GeneralExtension.recolor_sparse
#print axioms GeneralExtension.scale_representatives
#print axioms GeneralExtension.div_lag
#print axioms GeneralExtension.padded_widths
#print axioms GeneralExtension.debit_pair_fee
#print axioms GeneralExtension.exp_local
#print axioms GeneralExtension.Cycle.next_ne
#print axioms GeneralExtension.Cycle.next_unique
#print axioms GeneralExtension.Cycle.no_triangle
#print axioms GeneralExtension.Cycle.two_colors
#print axioms GeneralExtension.Cycle.rest_mem
#print axioms GeneralExtension.Cycle.tag_pack
#print axioms GeneralExtension.Cycle.tags_injective
#print axioms GeneralExtension.Cycle.pack_inj
#print axioms GeneralExtension.Cycle.graph_count
#print axioms GeneralExtension.Cycle.uniform_graph
#print axioms GeneralExtension.Cycle.pair_tags
#print axioms GeneralExtension.Cycle.free_graph
#print axioms GeneralExtension.Cycle.noncolor_graph
#print axioms GeneralExtension.diagonal_lower_all
#print axioms GeneralExtension.loss_upper_on
#print axioms GeneralExtension.exp_loss_lower
#print axioms GeneralExtension.restricted_below
#print axioms GeneralExtension.exp_loss_upper
#print axioms GeneralExtension.leading_loss
#print axioms GeneralExtension.leading_loss_scaled
#print axioms GeneralExtension.linear_candidate_lower
#print axioms GeneralExtension.linear_formula_lower
#print axioms GeneralExtension.occurs_of_copy
#print axioms GeneralExtension.copy_of_occurs
#print axioms GeneralExtension.linear_problem_eq
#print axioms GeneralExtension.singleton_in_small_core
#print axioms GeneralExtension.exact_linear_small



section
open Finset Turan Faces QLayer ManyParts
namespace ManyParts.Grid
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H : Graph V} {E : Finset V} {x y : V}
variable {p t T m d : ℕ} {q : Grid V (Fin (p+2)) t}
local notation "nV" => Fintype.card V

structure LinearRows (q : Grid V (Fin (p+2)) t) (H : Graph V) (T : ℕ) : Prop where
  active_left : ∃ x ∈ q.A, (q.ray H x).Nonempty
  active_right : ∃ y ∈ q.B, (q.ray H y).Nonempty
  fee_left : ∀ x ∈ q.A, ∀ y ∈ q.B, (q.ray H x).card ≤
    (q.against (q.ray H y)).card + q.debt H x y
  fee_right : ∀ x ∈ q.A, ∀ y ∈ q.B, (q.ray H y).card ≤
    (q.against (q.ray H x)).card + q.debt H x y
  paid : ∀ x ∈ q.A, ∀ y ∈ q.B, ¬intersectingRows (q.ray H x) (q.ray H y) →
    2*T ≤ q.debt H x y

theorem LinearRows.swap (h : q.LinearRows H T) : q.swap.LinearRows H T := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [ray_swap] using h.active_right
  · simpa only [ray_swap] using h.active_left
  · intro y hy x hx
    simpa only [ray_swap,against_swap,debt_swap] using h.fee_right x hx y hy
  · intro y hy x hx
    simpa only [ray_swap,against_swap,debt_swap] using h.fee_left x hx y hy
  intro y hy x hx hn
  rw [ray_swap,ray_swap] at hn
  rw [debt_swap]
  exact h.paid x hx y hy (fun hes => hn hes.flip)

theorem LinearRows.large_fee (h : q.LinearRows H T) (hx : x ∈ q.A) (hy : y ∈ q.B)
    (hBig : t*nV^(t-1) < (q.ray H x).card) : (q.ray H y).card ≤ q.debt H x y := by
  have h₁ := h.fee_right x hx y hy
  rwa [against_zero (q.ray_sub H x) hBig,zero_add] at h₁

theorem LinearRows.large_ray (h : q.LinearRows H T) (hr : q.Room m) (hb : q.Budget 1 d)
    (hx : x ∈ q.A) (hBig : t*nV^(t-1) < (q.ray H x).card) :
    q.raySum H + q.swap.raySum H ≤ d + q.totalDebt H := by
  obtain ⟨y,hy,he⟩ := h.active_right
  have ht := hb.one_line hr (q.ray_sub H y) he
  have h₁ := sum_le_sum (s:=q.A) (fun u hu => h.fee_left u hu y hy)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h₁
  have h₂ : ∑ v ∈ q.B.erase y, (q.ray H v).card ≤
      ∑ v ∈ q.B.erase y, ∑ u ∈ q.A,q.debt H u v :=
    sum_le_sum fun v hv => (h.large_fee hx (mem_erase.mp hv).2 hBig).trans
      (single_le_sum (f:=fun u => q.debt H u v) (fun _ _ => Nat.zero_le _) hx)
  rw [right_sum,totalDebt,sum_comm,← sum_erase_add _ _ (show y ∈ q.B from hy)]
  rw [← sum_erase_add q.B (fun v => ∑ u ∈ q.A,q.debt H u v) (show y ∈ q.B from hy)]
  unfold raySum
  omega

theorem LinearRows.small_rays (h : q.LinearRows H T)
    (hs : ∀ x ∈ q.A, (q.ray H x).card≤T) :
    2*q.raySum H ≤ 2*(∑ x ∈ q.A,(q.saved H x).card)+q.totalDebt H := by
  classical
  unfold raySum totalDebt
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  unfold saved
  split
  · exact Nat.le_add_right _ _
  rename_i hh
  push Not at hh
  obtain ⟨y,hy,hn⟩ := hh
  have hc := h.paid x hx y hy hn
  have hs' := hs x hx
  have hd := single_le_sum (f:=q.debt H x) (fun _ _ => Nat.zero_le _) hy
  rw [card_empty,mul_zero,zero_add]
  omega

theorem LinearRows.saved_one (h : q.LinearRows H T) (hb : q.Budget 1 d) (x : V) :
    q.A.card*(q.saved H x).card≤d := by
  obtain ⟨y,hy,S,hS⟩ := h.active_right
  have hs : q.saved H x ⊆ q.hitsSet S := fun E he => mem_filter.mpr
    ⟨q.ray_sub H x (q.saved_sub H x he),saved_cross (b₀:=q) hy H x E he S hS⟩
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans ((Nat.le_add_right _ _).trans
    (hb.fixed rfl S (q.ray_sub H y hS)))

theorem LinearRows.saved_pair (h : q.LinearRows H T) (hr : q.Room m) (hb : q.Budget 1 d)
    (x : V) (hy : y ∈ q.B) :
    q.A.card*(q.saved H x).card+q.B.card*(q.swap.saved H y).card≤d := by
  by_cases hx : (q.saved H x).Nonempty
  · by_cases hy' : (q.swap.saved H y).Nonempty
    · have hs := q.swap.saved_sub H y
      rw [ray_swap] at hs
      refine hb.crossed hr ((q.saved_sub H x).trans (q.ray_sub H x))
        (hs.trans (q.ray_sub H y)) hx hy' ?_
      exact fun E hE W hW => saved_cross (b₀:=q) hy H x E hE W (hs hW)
    rw [not_nonempty_iff_eq_empty.mp hy',card_empty,mul_zero,add_zero]
    exact h.saved_one hb x
  rw [not_nonempty_iff_eq_empty.mp hx,card_empty,mul_zero,zero_add]
  exact h.swap.saved_one hb.swap y

theorem LinearRows.saved_total (h : q.LinearRows H T) (hr : q.Room m) (hb : q.Budget 1 d) :
    (∑ x ∈ q.A,(q.saved H x).card)+(∑ y ∈ q.B,(q.swap.saved H y).card)≤d := by
  obtain ⟨x,_,hx⟩ := exists_max_image q.A (fun x => (q.saved H x).card)
    (card_pos.mp ((by decide : 0<2).trans_le q.wideA))
  obtain ⟨y,hy,hy'⟩ := exists_max_image q.B (fun y => (q.swap.saved H y).card)
    (card_pos.mp ((by decide : 0<2).trans_le q.wideB))
  have ha := sum_le_sum hx
  have hc := sum_le_sum hy'
  rw [sum_const,smul_eq_mul] at ha hc
  exact (Nat.add_le_add ha hc).trans (h.saved_pair hr hb x hy)

theorem LinearRows.bound (h : q.LinearRows H T) (hr : q.Room m) (hb : q.Budget 1 d)
    (hT : t*nV^(t-1)≤T) :
    q.raySum H+q.swap.raySum H≤d+q.totalDebt H := by
  by_cases ha : ∃ x∈q.A, T < (q.ray H x).card
  · obtain ⟨x,hx,hh⟩ := ha
    exact h.large_ray hr hb hx (hT.trans_lt hh)
  by_cases hc : ∃ x∈q.swap.A, T < (q.swap.ray H x).card
  · obtain ⟨x,hx,hh⟩ := hc
    have hl := h.swap.large_ray hr.swap hb.swap hx (hT.trans_lt hh)
    rw [total_swap,add_comm (q.swap.raySum H)] at hl
    exact hl
  push Not at ha hc
  have h₁ := h.small_rays ha
  have h₂ := h.swap.small_rays hc
  rw [total_swap] at h₂
  have h₃ := h.saved_total hr hb
  change _+(∑ y ∈ q.swap.A,(q.swap.saved H y).card)≤d at h₃
  omega

theorem bound_with_one_identification (hR : q.Room m) (hB : q.Budget 1 d)
    {Z : Graph V} (hz : Z ⊆ q.P t) (hn : Z.Nonempty)
    {row₁ row₂ : V → Graph V}
    (h₁ : ∀ y ∈ q.B, row₁ y ⊆ q.P t)
    (h₂ : ∀ y ∈ q.B, row₂ y ⊆ q.P t)
    (he : ∀ y ∈ q.B, (q.P t).card < (row₁ y).card+(row₂ y).card →
      intersectingRows (if (row₁ y).card ≤ (row₂ y).card then row₁ y else row₂ y) Z) :
    Z.card+∑ y ∈ q.B,(row₁ y).card+(∑ y ∈ q.B,(row₂ y).card) ≤
      q.B.card*(q.P t).card+d := by
  have hF (y) (hy : y∈q.B) : (row₁ y).card+(row₂ y).card ≤
      (q.P t).card+(q.against Z).card := by
    by_cases h : (q.P t).card < (row₁ y).card+(row₂ y).card
    · have h' := he y hy h
      split at h'
      · have hSub : row₁ y ⊆ q.against Z := fun E hE => mem_filter.mpr ⟨h₁ y hy hE,h' _ hE⟩
        exact (Nat.add_le_add (card_le_card hSub) (card_le_card (h₂ y hy))).trans_eq (add_comm _ _)
      have hSub : row₂ y ⊆ q.against Z := fun E hE => mem_filter.mpr ⟨h₂ y hy hE,h' _ hE⟩
      exact Nat.add_le_add (card_le_card (h₁ y hy)) (card_le_card hSub)
    exact (Nat.le_of_not_gt h).trans (Nat.le_add_right _ _)
  have hs := sum_le_sum hF
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_add] at hs
  have hl := hB.swap.one_line hR.swap (by rwa [swap_P]) hn
  rw [against_swap] at hl
  change q.B.card*(q.against Z).card+Z.card≤d at hl
  linarith only [hs,hl]

end ManyParts.Grid
end


section
open Finset Turan Faces QLayer ManyParts PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H G : Graph V} {J : Graph W} {S P B U : Finset V}
variable {k r j : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

structure PanelFor (H : Graph V) (k r : ℕ) (S P : Finset V) : Prop where
  disjoint : Disjoint S P
  edges : P.powersetCard r ⊆ H
  pairwise : PairwiseRich H k r P
  joins : ∀ x ∈ S, ∀ E ∈ P.powersetCard (r-1), insert x E ∈ H
  pairs : ∀ x ∈ S, ∀ y ∈ P, rich H k r {x,y}

theorem panel_subset {P' : Finset V} (h : PanelFor H k r S P) (hp : P' ⊆ P) :
    PanelFor H k r S P' := by
  refine ⟨h.disjoint.mono_right hp,?_,?_,?_,?_⟩
  · intro E he
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    exact h.edges (mem_powersetCard.mpr ⟨hsub.trans hp,hcard⟩)
  · exact fun x hx y hy hn => h.pairwise _ (hp hx) _ (hp hy) hn
  · intro x hx E he
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    exact h.joins x hx E (mem_powersetCard.mpr ⟨hsub.trans hp,hcard⟩)
  exact fun x hx y hy => h.pairs x hx y (hp hy)

def onColors (C : Finset (Fin k)) (c : V → Fin k) : Finset V := univ.filter (fun x => c x ∈ C)

def missingTrace (H : Graph V) (C : Finset (Fin k)) (c : V → Fin k) (r : ℕ) (x : V) :=
  tr (onColors C c) c (r-1) \ family H x

theorem choose_panel_for (hr : 3≤r) (hk : r≤k) {F : Graph V} (hF : F ⊆ tr U c k)
    (C : Finset (Fin k)) (hS : S ⊆ B)
    (hR : ∀ x ∈ S, ∀ y ∉ B, c y ∈ C → rich H k r {x,y})
    (hCost : shortfall H c r*nV^(k-r) +
      (∑ x ∈ S,(missingTrace H C c r x).card)*nV^(k-(r-1)) + B.card*nV^(k-1) < F.card) :
    ∃ R ∈ F, Disjoint R B ∧ PanelFor H k r S (R ∩ onColors C c) := by
  classical
  let M := tr univ c r \ trimmed H k r
  let L := S.biUnion (missingTrace H C c r)
  let Pbad := supersets M k ∪ supersets L k ∪ (F.filter (fun R => ¬Disjoint R B))
  have hM := sup_bound (absent_uniform c (trimmed H k r) r) hk
  have hL : Uniform L (r-1) := fun E he => by
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
    exact (mt.mp (mem_sdiff.mp hx).1).2.1
  have hB := cover_count (H:=F) (r:=k) (fun E he => (mt.mp (hF he)).2.1) (by omega) B
  have h₁ := (sup_bound (k:=k) hL (by omega)).trans (Nat.mul_le_mul_right _ card_biUnion_le)
  have h₂ : Pbad.card ≤ (supersets M k).card + (supersets L k).card + (F.filter (fun R => ¬Disjoint R B)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h₃ : Pbad.card<F.card := h₂.trans_lt
    (lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hM h₁) hB) hCost)
  obtain ⟨R,hR₁,hR₂⟩ := uncovered h₃
  have hNo (h : R ∈ supersets M k) : False := hR₂ (mem_union_left _ (mem_union_left _ h))
  have hNo' (h : R ∈ supersets L k) : False := hR₂ (mem_union_left _ (mem_union_right _ h))
  have hD : Disjoint R B := by
    by_contra hn
    exact hR₂ (mem_union_right _ (mem_filter.mpr ⟨hR₁,hn⟩))
  have hR' := hF hR₁
  have hFull := complete_reps hR' (fun h => hNo h)
  refine ⟨R,hR₁,hD,⟨(hD.symm.mono hS inter_subset_left),?_ ,?_ ,?_ ,?_⟩⟩
  · intro E he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    exact (mem_filter.mp (hFull (mem_powersetCard.mpr ⟨hs.trans inter_subset_left,hc⟩))).1
  · have hh := full_rich hr hk (mt.mp hR').2.1 hFull
    exact fun x hx y hy hn => hh _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 hn
  · intro x hx E he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    have hh (h : insert x E ∉ H) : E ∈ missingTrace H C c r x := by
      refine mem_sdiff.mpr ⟨mt.mpr ⟨hs.trans inter_subset_right,hc,?_⟩,?_⟩
      · exact (mt.mp hR').2.2.mono (hs.trans inter_subset_left)
      exact fun hn => h (mem_family.mp hn).2
    by_contra hn
    exact hNo' (sup_mem.mpr ⟨(mt.mp hR').2.1,E,mem_biUnion.mpr ⟨x,hx,hh hn⟩,hs.trans inter_subset_left⟩)
  intro x hx y hy
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  exact hR _ hx _ (fun hyB => disjoint_left.mp hD hy₁ hyB) (mem_filter.mp hy₂).2

theorem copy_from_panel (hu : Uniform H r) (hJ : Uniform J r) (hr : 3≤r)
    (hW : Fintype.card W=k+1) {g : W ↪ V} {D : Finset W} {L : Graph W}
    (hGuide : PanelFor H k r S P) (hFixed : D.map g=S) (hPanel : ((univ : Finset W) \ D).map g=P)
    (hCore : ∀ E ∈ J, 2 ≤ (E ∩ D).card → E.map g ∈ H)
    (hL : L ⊆ pairsToFill J) (hf : ∀ Q ∈ pairsToFill J, Q ⊆ D → Q ∈ L)
    {f : Finset W → Finset V} (hFill : filled H g L f) :
    copy J H := by
  have hM {E : Finset W} (h : Disjoint E D) : E.map g ⊆ P := by
    rw [← hPanel,map_subset_map]
    exact subset_sdiff.mpr ⟨subset_univ _,h⟩
  have hFx (x : W) (hx : x ∈ D) : g x ∈ S := hFixed ▸ mem_map_of_mem g hx
  have hPx (x : W) (hx : x ∉ D) : g x ∈ P := hPanel ▸ mem_map_of_mem g (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  have hEdge (E : Finset W) (he : E ∈ J) : E.map g ∈ H := by
    by_cases hd : 2≤(E ∩ D).card
    · exact hCore E he hd
    by_cases hED : Disjoint E D
    · exact hGuide.edges (mem_powersetCard.mpr ⟨hM hED,by rw [card_map,hJ _ he]⟩)
    obtain ⟨x,hxE,hxD⟩ := not_disjoint_iff.mp hED
    have hs : E ∩ D = {x} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxE,hxD⟩)) (by rw [card_singleton]; omega)).symm
    have hSmall : Disjoint (E.erase x) D := by
      apply disjoint_left.mpr
      intro y hy hyD
      have hy' : y ∈ ({x} : Finset W) := hs ▸ mem_inter.mpr ⟨(mem_erase.mp hy).2,hyD⟩
      exact (mem_erase.mp hy).1 (mem_singleton.mp hy')
    have hCard : ((E.erase x).map g).card=r-1 := by
      rw [card_map,card_erase_of_mem hxE,hJ _ he]
    have hH := hGuide.joins _ (hFx _ hxD) _ (mem_powersetCard.mpr ⟨hM hSmall,hCard⟩)
    rwa [← map_insert,insert_erase hxE] at hH
  have hRich (Q) (hq : Q ∈ pairsToFill J \ L) : rich H k r (Q.map g) := by
    obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp (all_mem.mp (mem_filter.mp (mem_sdiff.mp hq).1).1)
    rw [map_insert,map_singleton]
    by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
    · have hp : ({a,b} : Finset W) ⊆ D := insert_subset ha (singleton_subset_iff.mpr hb)
      exact ((mem_sdiff.mp hq).2 (hf _ (mem_sdiff.mp hq).1 hp)).elim
    · exact hGuide.pairs _ (hFx _ ha) _ (hPx _ hb)
    · rw [Finset.pair_comm]
      exact hGuide.pairs _ (hFx _ hb) _ (hPx _ ha)
    exact hGuide.pairwise _ (hPx _ ha) _ (hPx _ hb) (g.injective.ne hn)
  obtain ⟨F,hF'⟩ := fill_guide hu hr hW g L (pairsToFill J) hL (filter_subset _ _) hFill hRich
  exact ⟨g,hEdge,F,hF'⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {S E P Z : Finset V} {D : Finset W}
variable {x y z : V} {a b d : W} {k r : ℕ}

theorem combine_on (e : D ≃ S) (f : ↥((univ : Finset W) \ D) ≃ P) (hd : Disjoint S P) :
    ∃ g : W ↪ V,
      (∀ w (hw : w ∈ D), g w=(e ⟨w,hw⟩).val) ∧
      (∀ w (hw : w ∈ (univ : Finset W) \ D), g w=(f ⟨w,hw⟩).val) ∧
      D.map g=S ∧ ((univ : Finset W) \ D).map g=P := by
  let g (w : W) : V :=
    if h : w ∈ D then (e ⟨w,h⟩).val else (f ⟨w,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩).val
  have ge (w) (hw : w ∈ D) : g w = (e ⟨w,hw⟩).val := dif_pos hw
  have gf (w) (hw : w ∈ (univ : Finset W) \ D) : g w=(f ⟨w,hw⟩).val := dif_neg (mem_sdiff.mp hw).2
  have ginj : Function.Injective g := by
    intro u w h
    by_cases hu : u ∈ D <;> by_cases hw : w ∈ D
    · rw [ge u hu,ge w hw] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · rw [ge u hu,gf w (mem_sdiff.mpr ⟨mem_univ _,hw⟩)] at h
      exact (disjoint_left.mp hd (e ⟨u,hu⟩).property (h.symm ▸ (f ⟨w,_⟩).property)).elim
    · rw [gf u (mem_sdiff.mpr ⟨mem_univ _,hu⟩),ge w hw] at h
      exact (disjoint_right.mp hd (f ⟨u,_⟩).property (h.symm ▸ (e ⟨w,hw⟩).property)).elim
    rw [gf u (mem_sdiff.mpr ⟨mem_univ _,hu⟩),gf w (mem_sdiff.mpr ⟨mem_univ _,hw⟩)] at h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))
  let G : W ↪ V := ⟨g,ginj⟩
  refine ⟨G,ge,gf,?_ ,?_⟩
  · apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      change g w ∈ S
      rw [ge w hw]
      exact (e ⟨w,hw⟩).property
    rw [card_map]
    simpa only [Fintype.card_coe] using (Fintype.card_congr e).ge
  · apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      change g w ∈ P
      rw [gf w hw]
      exact (f ⟨w,hw⟩).property
    rw [card_map]
    have he := Fintype.card_congr f
    simpa only [Fintype.card_coe] using he.ge

theorem pin_core_panel (hu : Uniform H r) (hJ : Uniform J r) (hl : linearCore J) (hr : 3≤r)
    (hW : Fintype.card W=k+1) (hD : D ∈ J) (hS : S ∈ H) (hk : P.card+r=k+1)
    (hP : PanelFor H k r S P) : copy J H := by
  have he : D.card=S.card := (hJ _ hD).trans (hu _ hS).symm
  have hf : (univ \ D).card=P.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hW,hJ _ hD]
    omega
  obtain ⟨g,_,_,hgD,hgP⟩ := combine_on (D.equivOfCardEq he) ((univ \ D).equivOfCardEq hf) hP.disjoint
  refine copy_from_panel hu hJ hr hW hP hgD hgP ?_ (empty_subset _) ?_
    (f:=fun _ => ∅) (by simp [filled])
  · intro T hT hCard
    by_cases ht : T=D
    · rwa [ht,hgD]
    exact (not_le_of_gt (show (T ∩ D).card<2 from by have := hl T hT D hD ht; omega) hCard).elim
  intro Q hQ h
  exact ((mem_filter.mp hQ).2 _ hD h).elim

theorem third_uncovered (hP : CorePair J k (r-2) a b) (hr : 3≤r) (hk : r<k) (hb : deg J {b}≤1) :
    ∃ d : W, d ≠ a ∧ d ≠ b ∧ ∀ E ∈ J, ¬ ({b,d} : Finset W) ⊆ E := by
  have hu : Uniform J r := by
    simpa only [show r-2+2=r by omega] using hP.uniform
  let L := J.filter (b ∈ ·)
  have hL : L.card ≤ 1 := by simpa only [deg,singleton_subset_iff] using hb
  by_cases h : L.Nonempty
  · obtain ⟨E,hE⟩ := h
    have hE' := mem_filter.mp hE
    have hu' : (insert a E).card < Fintype.card W := by
      have hh := card_insert_le a E
      rw [hu _ hE'.1] at hh
      rw [hP.card_ground]
      omega
    obtain ⟨d,hd⟩ := exists_mem_notMem_of_card_lt_card (show (insert a E).card < (univ : Finset W).card from by rwa [card_univ])
    have hdA : d ≠ a := fun he => hd.2 (mem_insert.mpr (Or.inl he))
    have hdE : d ∉ E := fun he => hd.2 (mem_insert_of_mem he)
    refine ⟨d,hdA,fun he => hdE (he ▸ hE'.2),?_⟩
    intro T ht ht'
    have hEq := card_le_one.mp hL _ (mem_filter.mpr ⟨ht,ht' (by simp)⟩) _ hE
    exact hdE (hEq ▸ ht' (by simp))
  have hlt : ({a,b} : Finset W).card < (univ : Finset W).card := by
    rw [card_pair hP.distinct,card_univ,hP.card_ground]
    omega
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨d,fun h => hd (mem_insert.mpr (Or.inl h)),fun h => hd (mem_insert_of_mem (mem_singleton.mpr h)),?_⟩
  exact fun E hE he => h ⟨E,mem_filter.mpr ⟨hE,he (by simp)⟩⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H F X : Graph V} {U S B R E : Finset V}
variable {k r j m : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

def repsOver (X : Graph V) (U : Finset V) (c : V → Fin k) :=
  (tr U c k).filter (fun R => ∃ E ∈ X, E ⊆ R)

theorem reps_over_count (hX : X ⊆ tr U c j) (hj : j≤k) (hU : ∀ i, m ≤ (part U c i).card) :
    X.card*m^(k-j) ≤ (repsOver X U c).card*k.choose j := by
  let F := repsOver X U c
  have hh := sum_le_sum (s:=X) (fun E hE => reps_extend (hX hE) hj hU)
  rw [sum_const,smul_eq_mul,← obs_sum] at hh
  have h1 (W) (hw : W ∈ tr U c k) : observed X W ≤ if W ∈ F then k.choose j else 0 := by
    by_cases hm : W ∈ F
    · rw [if_pos hm]
      apply (card_le_card (show X.filter (· ⊆ W) ⊆ W.powersetCard j from fun E he =>
        mem_powersetCard.mpr ⟨(mem_filter.mp he).2,(mt.mp (hX (mem_filter.mp he).1)).2.1⟩)).trans_eq
      rw [card_powersetCard,(mt.mp hw).2.1]
    rw [if_neg hm]
    have he : (X.filter (· ⊆ W))=∅ := eq_empty_of_forall_notMem (fun E he =>
      hm (mem_filter.mpr ⟨hw,E,(mem_filter.mp he).1,(mem_filter.mp he).2⟩))
    simp [observed,he]
  have h₂ := sum_le_sum h1
  rw [← sum_filter,sum_const,smul_eq_mul,show (tr U c k).filter (· ∈ F)=F from by
    ext W
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)] at h₂
  exact hh.trans h₂

theorem panel_color_size (hw : R ∈ tr U c k) (C : Finset (Fin k)) :
    (R ∩ onColors C c).card=C.card := by
  have hI := (mt.mp hw).2.2
  have hImage : R.image c = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin,card_image_of_injOn hI,(mt.mp hw).2.1])
  have hEq : (R ∩ onColors C c).image c=C := by
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp (mem_inter.mp hx).2).2
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hImage ▸ mem_univ i)
    exact mem_image_of_mem c (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  exact (card_image_of_injOn (hI.mono inter_subset_left)).symm.trans (congrArg Finset.card hEq)

theorem choose_panel_over (hr : 3≤r) (hk : r≤k) (hj : j≤k)
    (C : Finset (Fin k)) (hS : S ⊆ B) (hX : X ⊆ tr (onColors C c) c j)
    (hm : ∀ i, m≤width c i)
    (hR : ∀ x ∈ S, ∀ y ∉ B, c y ∈ C → rich H k r {x,y})
    (hCost : k.choose j*(shortfall H c r*nV^(k-r) +
      (∑ x ∈ S,(missingTrace H C c r x).card)*nV^(k-(r-1)) + B.card*nV^(k-1)) <
      X.card*m^(k-j)) :
    ∃ E ∈ X, ∃ P, E ⊆ P ∧ P.card=C.card ∧ Disjoint P B ∧ PanelFor H k r S P := by
  let F := repsOver X univ c
  have hXF : X ⊆ tr univ c j := fun E hE => mt.mpr ⟨subset_univ _,(mt.mp (hX hE)).2⟩
  have hp := reps_over_count hXF hj hm
  let cost := shortfall H c r*nV^(k-r) + (∑ x ∈ S,(missingTrace H C c r x).card)*nV^(k-(r-1)) + B.card*nV^(k-1)
  have hCo : cost < F.card := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (k.choose j) h
    rw [mul_comm cost] at hh
    exact (not_le_of_gt hCost) (hp.trans hh) 
  obtain ⟨R,hR₁,hD,hPanel⟩ := choose_panel_for hr hk (F:=F) (fun _ h => (mem_filter.mp h).1) C hS hR hCo
  obtain ⟨hRt,E,he,hER⟩ := mem_filter.mp hR₁
  let P := R ∩ onColors C c
  exact ⟨E,he,P,subset_inter hER (mt.mp (hX he)).1,panel_color_size hRt C,hD.mono_left inter_subset_left,hPanel⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {S E R U : Finset V} {x y : V} {a b : W}
variable {k r t d m a₁ b₁ : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

theorem panel_weighted_charge
    (hu : Uniform H r) (hJ : Uniform J r) (hr : 3 ≤ r) (hk : r ≤ k)
    (hW : Fintype.card W=k+1) (hS : S.card=k-1) (hne : a ≠ b)
    (hJab : ∀ T ∈ J, ¬ ({a,b} : Finset W) ⊆ T)
    (hH : ¬ copy J H) (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y)
    (hDis : Disjoint S E)
    (hOld : S.powersetCard r ⊆ H) (hRich : PairwiseRich H k r S)
    (hX : ∀ z ∈ S, rich H k r {x,z}) (hY : ∀ z ∈ S, rich H k r {y,z})
    (cost : ℕ) (ha : cost*deg J {a} ≤ (k-1).choose (r-1))
    (hb : cost*deg J {b} ≤ (k-1).choose (r-1)) :
    cost ≤ (missingLinks H S x r).card+(missingLinks H S y r).card := by
  have hnX : x ∉ S := fun h => disjoint_left.mp hDis h hx
  have hnY : y ∉ S := fun h => disjoint_left.mp hDis h hy
  have ho : (other a b).card=S.card := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,card_pair hne,hW,hS]
    omega
  let e := (other a b).equivOfCardEq ho
  have hA (T) (hT : T ∈ J) (haT : a ∈ T) : T.erase a ⊆ other a b := by
    intro z hz
    obtain ⟨ha,hz⟩ := mem_erase.mp hz
    exact other_mem.mpr ⟨ha,fun he => hJab T hT (insert_subset haT (singleton_subset_iff.mpr (he ▸ hz)))⟩
  have hB (T) (hT : T ∈ J) (hbT : b ∈ T) : T.erase b ⊆ other a b := by
    intro z hz
    obtain ⟨hb,hz⟩ := mem_erase.mp hz
    exact other_mem.mpr ⟨fun he => hJab T hT (insert_subset (he ▸ hz) (singleton_subset_iff.mpr hbT)),hb⟩
  have hp : Fintype.card ↥S=k-1 := (Fintype.card_coe S).trans hS
  have hp' : 0 < (Fintype.card ↥S).choose (r-1) := by rw [hp]; exact Nat.choose_pos (by omega)
  have ha' : cost*(links J a (other a b)).card ≤ (Fintype.card ↥S).choose (r-1) := by rw [links_size _ hA,hp]; exact ha
  have hb' : cost*(links J b (other a b)).card ≤ (Fintype.card ↥S).choose (r-1) := by rw [links_size _ hB,hp]; exact hb
  apply two_link_charge e (links J a (other a b)) (links J b (other a b))
    (missingLinks H S x r) (missingLinks H S y r) _ (links_uniform _ hJ hA) (links_uniform _ hJ hB)
    (fun _ h => all_mem.mp (mem_filter.mp h).1) (fun _ h => all_mem.mp (mem_filter.mp h).1) ha' hb' hp'
  intro p
  by_contra! hm
  have hm₁ (T) (hT : T ∈ links J a (other a b)) :
      insert x ((T.map p.toEmbedding).map (Function.Embedding.subtype (· ∈ S))) ∈ H := by
    by_contra! hn
    exact hm.1 _ hT (mem_filter.mpr ⟨all_mem.mpr (by rw [card_map]; exact links_uniform _ hJ hA T hT),hn⟩)
  have hm₂ (T) (hT : T ∈ links J b (other a b)) :
      insert y ((T.map p.toEmbedding).map (Function.Embedding.subtype (· ∈ S))) ∈ H := by
    by_contra! hn
    exact hm.2 _ hT (mem_filter.mpr ⟨all_mem.mpr (by rw [card_map]; exact links_uniform _ hJ hB T hT),hn⟩)
  let g := pinEmbedding p hne hxy hnX hnY
  have ga : g a=x := pin_a p x y
  have gb : g b=y := pin_b p hne x y
  have gr (z : W) (hz : z ∈ other a b) : g z ∈ S := by
    change pin p x y z ∈ S
    rw [pin_rest p x y hz]
    exact (p ⟨z,hz⟩).property
  have hMaps (T : Finset W) (hT : T ⊆ other a b) : T.map g ⊆ S := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    exact gr _ (hT hw)
  have hall (T) (hT : T ∈ J) : T.map g ∈ H := by
    by_cases ht : a ∈ T
    · have he := hm₁ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hT,ht⟩))
      rwa [← pin_map (g:=g) rfl (hA _ hT ht),← ga,← map_insert,insert_erase ht] at he
    by_cases hbT : b ∈ T
    · have he := hm₂ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hT,hbT⟩))
      rwa [← pin_map (g:=g) rfl (hB _ hT hbT),← gb,← map_insert,insert_erase hbT] at he
    exact hOld (mem_powersetCard.mpr ⟨hMaps _ (fun z hz => other_mem.mpr
      ⟨fun e => ht (e ▸ hz),fun e => hbT (e ▸ hz)⟩),by rw [card_map,hJ _ hT]⟩)
  have heq : E ∩ Ground g=({a,b} : Finset W).map g := by
    refine Subset.antisymm ?_ (subset_inter ?_ (map_subset_map.mpr (subset_univ _)))
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_inter.mp hz
      obtain ⟨u,_,rfl⟩ := mem_map.mp hb
      by_cases ha' : u=a
      · subst u
        exact mem_map_of_mem _ (mem_insert_self _ _)
      by_cases hb' : u=b
      · subst u
        exact mem_map_of_mem _ (mem_insert_of_mem (mem_singleton_self _))
      exact (disjoint_left.mp hDis (gr _ (other_mem.mpr ⟨ha',hb'⟩)) ha).elim
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    rcases mem_insert.mp hu with rfl|hu
    · rwa [ga]
    rw [mem_singleton.mp hu,gb]
    exact hy
  apply hH
  refine copy_from_one hu hr hW hall (P:={a,b})
    (mem_filter.mpr ⟨all_mem.mpr (card_pair hne),hJab⟩) he heq ?_
  intro Q hQ hneQ
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (all_mem.mp (mem_filter.mp hQ).1)
  have pair (i j : W) : ({i,j} : Finset W).map g = {g i,g j} := by simp
  rw [pair]
  by_cases hi : i ∈ other a b
  · by_cases hj : j ∈ other a b
    · exact hRich _ (gr _ hi) _ (gr _ hj) (fun h => hij (g.injective h))
    have hj' : j=a ∨ j=b := by simpa only [other_mem,not_and_or,not_not] using hj
    rcases hj' with rfl|rfl
    · rw [ga,Finset.pair_comm]
      exact hX _ (gr _ hi)
    rw [gb,Finset.pair_comm]
    exact hY _ (gr _ hi)
  have hi' : i=a ∨ i=b := by simpa only [other_mem,not_and_or,not_not] using hi
  by_cases hj : j ∈ other a b
  · rcases hi' with rfl|rfl
    · rw [ga]
      exact hX _ (gr _ hj)
    rw [gb]
    exact hY _ (gr _ hj)
  have hj' : j=a ∨ j=b := by simpa only [other_mem,not_and_or,not_not] using hj
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl
  · contradiction
  · contradiction
  · exact (hneQ (by rw [Finset.pair_comm])).elim
  contradiction


theorem rate_eq_sub (hk : t+2 ≤ k) :
    (k-1).choose (t+1) = rate k t + (k-2).choose (t+1) := by
  rw [show k-1=(k-2)+1 by omega, show t+1=t.succ by rfl,Nat.choose_succ_succ]
  rfl

theorem panel_charge_all_rich (hP : CorePair J k t a b) (hu : Uniform H (t+2))
    (hf : ¬copy J H) (ht : 1≤t) (hk : t+2≤k)
    (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) (hxy : c x=c y)
    (hw : R ∈ tr univ c k) (hW : R.powersetCard (t+2) ⊆ trimmed H k (t+2))
    (hd : Disjoint R E)
    (hBoth : ∀ z ∈ R, c z ≠ c x → z ∈ friends H k (t+2) x ∩ friends H k (t+2) y) :
    (k-1).choose (t+1) ≤ observed (risk H c (t+2) x) R + observed (risk H c (t+2) y) R := by
  obtain ⟨S,hs,hc,ha⟩ := omit_one hw (c x)
  have hb : ∀ z ∈ S, c z ≠ c y := by rw [← hxy]; exact ha
  have hOld : S.powersetCard (t+2) ⊆ H := fun E hE =>
    (mem_filter.mp (hW (mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hE).1.trans hs,(mem_powersetCard.mp hE).2⟩))).1
  have hRich : PairwiseRich H k (t+2) S := fun _ ha _ hb =>
    full_rich (by omega) hk (mt.mp hw).2.1 hW _ (hs ha) _ (hs hb)
  exact (panel_weighted_charge hu hP.uniform (by omega) hk hP.card_ground hc hP.distinct hP.separate
    hf he hx hy hn (hd.mono_left hs) hOld hRich
    (fun z hz => (friend_mem.mp (mem_inter.mp (hBoth z (hs hz) (ha z hz))).1).2)
    (fun z hz => (friend_mem.mp (mem_inter.mp (hBoth z (hs hz) (ha z hz))).2).2)
    ((k-1).choose (t+1))
    (by simpa using Nat.mul_le_mul_left ((k-1).choose (t+1)) hA)
    (by simpa using Nat.mul_le_mul_left ((k-1).choose (t+1)) hB)).trans
    (Nat.add_le_add (missing_in_risk hw hs ha) (missing_in_risk hw hs hb))

noncomputable def commonPool (H : Graph V) (c : V → Fin k) (t : ℕ) (x y : V) :=
  part univ c (c x) ∪ (friends H k (t+2) x ∩ friends H k (t+2) y)

theorem core_strong_sum (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2≤k) (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) (hxy : c x=c y)
    (hb : ∀ i, b₁ ≤ width c i) (hs : shortfall H c (t+2) ≤ a₁*nV^(t+1)) :
    ((tr univ c k).card * rate k t + (tr (commonPool H c t x y) c k).card * (k-2).choose (t+1)) *
        b₁^(t+1) ≤
      ((risk H c (t+2) x).card+(risk H c (t+2) y).card)*(tr univ c k).card +
      ((a₁+(t+2))*nV^(k-1))*((k-1).choose (t+1)*b₁^(t+1)) := by
  let R := tr univ c k
  let F := tr (commonPool H c t x y) c k
  let T := (k-1).choose (t+1)
  let C := rate k t
  let D₀ := (k-2).choose (t+1)
  let G := supersets (tr univ c (t+2) \ trimmed H k (t+2)) k
  let D := G ∪ R.filter (fun W => ¬Disjoint W E)
  have hF : F ⊆ R := fun W hw => mt.mpr ⟨subset_univ _,(mt.mp hw).2⟩
  have hCD : T=C+D₀ := rate_eq_sub hk
  have h₁ : G.card ≤ a₁*nV^(k-1) := by
    have h := sup_bound (absent_uniform c (trimmed H k (t+2)) (t+2)) hk
    apply (h.trans (Nat.mul_le_mul_right _ hs)).trans_eq
    rw [mul_assoc,← pow_add,show t+1+(k-(t+2))=k-1 by omega]
  have h₂ := cover_count (H:=R) (r:=k) (fun _ h => (mt.mp h).2.1) (by omega) E
  rw [hu _ he] at h₂
  have hD : D.card ≤ (a₁+(t+2))*nV^(k-1) := by
    rw [add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
  let X := risk H c (t+2) x
  let Y := risk H c (t+2) y
  have hv (W) (hw : W ∈ R) : C+(if W ∈ F then D₀ else 0) ≤
      observed X W + observed Y W + (if W ∈ D then T else 0) := by
    by_cases hd : W ∈ D
    · rw [if_pos hd]
      split <;> omega
    rw [if_neg hd,add_zero]
    have hw' : W.powersetCard (t+2) ⊆ trimmed H k (t+2) :=
      complete_reps hw (fun he => hd (mem_union_left _ he))
    have hdis : Disjoint W E := by
      by_contra hh
      exact hd (mem_union_right _ (mem_filter.mpr ⟨hw,hh⟩))
    split
    · rename_i hfW
      rw [← hCD]
      exact panel_charge_all_rich hP hu hf ht hk hA hB he hx hy hn hxy hw hw' hdis (fun z hz hne => by
        rcases mem_union.mp ((mt.mp hfW).1 hz) with hp|hp
        · exact (hne (part_mem.mp hp).2).elim
        exact hp)
    rw [add_zero]
    exact core_representative_charge hP hu hf ht hk he hx hy hn hxy hw hw' hdis
  have hh := sum_le_sum hv
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,
    show R.filter (· ∈ F) = F from by ext W; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hF h)] at hh
  have hd₂ : (R.filter (· ∈ D)).card ≤ (a₁+(t+2))*nV^(k-1) :=
    (card_le_card (fun _ h => (mem_filter.mp h).2 : R.filter (· ∈ D) ⊆ D)).trans hD
  have hsum : ∑ W ∈ R, (observed X W+observed Y W+(if W ∈ D then T else 0)) =
      (∑ W ∈ R, observed X W)+(∑ W ∈ R, observed Y W)+(R.filter (· ∈ D)).card*T := by
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  rw [hsum] at hh
  have ha := Nat.mul_le_mul_right (b₁^(t+1)) hh
  rw [add_mul,add_mul,mul_assoc _ T] at ha
  rw [add_mul]
  refine ha.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hd₂))
  rw [add_mul,add_mul]
  exact Nat.add_le_add (obs_total c hb (risk_uni hu c x)) (obs_total c hb (risk_uni hu c y))

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {E : Finset V} {x y : V} {a b : W}
variable {k t D lo g M z : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

def strongFee (k t D : ℕ) :=
  2*reserve k (t+2) + (D+(t+2))*(k-1).choose (t+1)*(2*k)^k

theorem core_strong_fee (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2≤k) (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (he : E ∈ H) (hx : x ∈ E) (hy : y ∈ E) (hn : x ≠ y) (hxy : c x=c y)
    (hb : ∀ i, lo≤width c i) (hs : shortfall H c (t+2) ≤ D*nV^(t+1))
    (hl : nV≤2*k*lo) (hg : nV≤M*g) (hP' : ∀ i, g≤(part (commonPool H c t x y) c i).card) :
    M^k*(rate k t*lo^(t+1)) + (k-2).choose (t+1)*lo^(t+1) ≤
      M^k*(deg (tr univ c (t+2) \ H) {x} + deg (tr univ c (t+2) \ H) {y} + strongFee k t D*nV^t) := by
  let R := tr univ c k
  let F := tr (commonPool H c t x y) c k
  let T := (k-1).choose (t+1)
  let C := rate k t
  let X := risk H c (t+2) x
  let Y := risk H c (t+2) y
  let dx := deg (tr univ c (t+2) \ H) {x}
  let dy := deg (tr univ c (t+2) \ H) {y}
  have hp : 0<nV := Fintype.card_pos_iff.mpr ⟨x⟩
  have h₁ : lo≤nV := (hb (c x)).trans (card_le_univ _)
  have h₂ : lo^k≤R.card := reps_min hb
  have h₃ : nV^k≤(2*k)^k*R.card := by
    have h := Nat.pow_le_pow_left hl k
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ h₂)
  have h₄ : 0<R.card := (pow_pos (Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hl; omega) : 0<lo) k).trans_le h₂
  have hh := core_strong_sum hu hP hf ht hk hA hB he hx hy hn hxy hb hs
  have hg' : (D+(t+2))*nV^(k-1)*(T*lo^(t+1)) ≤ R.card*((D+(t+2))*T*(2*k)^k*nV^t) := by
    calc
      _ ≤ (D+(t+2))*nV^(k-1)*(T*nV^(t+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
      _ = (D+(t+2))*T*(nV^(k-1)*nV)*nV^t := by ring
      _ = (D+(t+2))*T*nV^k*nV^t := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ (D+(t+2))*T*((2*k)^k*R.card)*nV^t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
      _ = _ := by ring
  have hr₁ : X.card + Y.card ≤ dx+dy+2*reserve k (t+2)*nV^t := by
    have h₁ := risk_bound H c (by omega : 3≤t+2) x
    have h₂ := risk_bound H c (by omega : 3≤t+2) y
    rw [Nat.add_sub_cancel] at h₁ h₂
    change X.card≤dx+reserve k (t+2)*nV^t at h₁
    change Y.card≤dy+reserve k (t+2)*nV^t at h₂
    nlinarith only [h₁,h₂]
  have hf' := reps_min hP'
  have hc : R.card ≤ M^k*F.card := by
    have hr : R.card≤nV^k := uni_cap (fun _ he => (mt.mp he).2.1)
    have h := Nat.pow_le_pow_left hg k
    rw [mul_pow] at h
    exact hr.trans (h.trans (Nat.mul_le_mul_left _ hf'))
  have hbound : (R.card*C+F.card*(k-2).choose (t+1))*lo^(t+1) ≤
      R.card*(dx+dy+strongFee k t D*nV^t) := by
    refine hh.trans ?_
    have hr₂ := Nat.mul_le_mul_right R.card hr₁
    refine (Nat.add_le_add hr₂ hg').trans_eq ?_
    unfold strongFee T
    ring
  apply Nat.le_of_mul_le_mul_left _ h₄
  calc
    _ ≤ M^k*((R.card*C+F.card*(k-2).choose (t+1))*lo^(t+1)) := by
      calc
        _ = (M^k*(R.card*C)+R.card*(k-2).choose (t+1))*lo^(t+1) := by unfold C; ring
        _ ≤ (M^k*(R.card*C)+(M^k*F.card)*(k-2).choose (t+1))*lo^(t+1) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)
        _ = _ := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hbound).trans_eq (by ring)

theorem strongFee_large (hz : reserve k (t+2)≤z) (hr : t+2≤z) :
    strongFee k t (3*z) ≤ (2+4*((k-1).choose (t+1)*(2*k)^k))*z := by
  have h := Nat.mul_le_mul_right ((k-1).choose (t+1)*(2*k)^k) (show 3*z+(t+2)≤4*z by omega)
  unfold strongFee
  nlinarith only [h,hz]

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {E U : Finset V} {x y : V} {a b : W}
variable {k t n d z : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

theorem turan_growth (ht : 1≤t) (hk : t+2≤k) (hd : d≤n) :
    turan k (t+2) (n-d) + d*((k-1).choose (t+1)*(n/k)^(t+1)) ≤
      turan k (t+2) n + d*((k-1).choose (t+1)*((t+1)*d*n^t)) := by
  let T := (k-1).choose (t+1)
  let m := n/k
  let lo := (n-d)/k
  have hg : ∀ i≤d, turan k (t+2) (n-d)+i*(T*lo^(t+1)) ≤ turan k (t+2) (n-d+i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h₁ := ih (by omega)
      have h₂ := increment_low (n:=n-d+i) (k:=k) (r:=t+1) (by omega) (by omega)
      have h₃ := Nat.mul_le_mul_left T
        (Nat.pow_le_pow_left (Nat.div_le_div_right (show n-d ≤ n-d+i by omega) : lo ≤ (n-d+i)/k) (t+1))
      change turan k (t+2) (n-d+i)+T*((n-d+i)/k)^(t+1) ≤ turan k (t+2) (n-d+i+1) at h₂
      change turan k (t+2) (n-d)+(i+1)*(T*lo^(t+1)) ≤ turan k (t+2) (n-d+(i+1))
      rw [add_mul,one_mul,← Nat.add_assoc (n-d) i 1]
      change T*lo^(t+1) ≤ T*((n-d+i)/k)^(t+1) at h₃
      omega
  have hN : n-d+d=n := Nat.sub_add_cancel hd
  have hA := hg d le_rfl
  rw [hN] at hA
  by_cases hn : 0<n
  · have hh := pow_orbit (a:=m) (b:=lo) hn (Nat.div_le_self _ _) ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      (div_lag (by omega : 0<k) n d) t
    have hh' := Nat.mul_le_mul_left d (Nat.mul_le_mul_left T hh)
    change turan k (t+2) (n-d) + d*(T*m^(t+1)) ≤ turan k (t+2) n + d*(T*((t+1)*d*n^t))
    nlinarith only [hA,hh']
  have hn' : n=0 := by omega
  have hd' : d=0 := by omega
  subst n
  subst d
  simp

def deletionError (k t : ℕ) := smallError k t + t+1+9*((k-1).choose (t+1))*(t+1)

theorem near_top_sum (hu : Uniform H (t+2)) (hf : ¬copy J H) (ht : 1≤t) (hk : t+2≤k)
    (hOrd : ∀ m≥nV-3, ex (t+2) m (forbid J) ≤ turan k (t+2) m)
    (hHigh : turan k (t+2) nV ≤ H.card + lead k t nV + (smallError k t+(t+1))*nV^t)
    (hU : U.card ≤ 3) :
    U.card*((k-1).choose (t+1)*(nV/k)^(t+1)) ≤
      (∑ x ∈ U, deg H {x}) + lead k t nV + deletionError k t * nV^t := by
  have hHer (S : Finset V) : forbid J _ (DegreeCost.induced H S) := fun h => hf (copy_induced S h)
  have hd := DegreeCost.delete hu hHer U
  have h₁ := turan_growth ht hk (card_le_univ U)
  have h₂ := hOrd (nV-U.card) (Nat.sub_le_sub_left hU nV)
  have hh : U.card*((k-1).choose (t+1)*((t+1)*U.card*nV^t)) ≤
      (9*((k-1).choose (t+1))*(t+1))*nV^t := by
    calc
      _ = U.card^2*(((k-1).choose (t+1))*(t+1))*nV^t := by ring
      _ ≤ 9*(((k-1).choose (t+1))*(t+1))*nV^t := by
        gcongr
        exact (Nat.pow_le_pow_left hU 2)
      _ = _ := by ring
  unfold deletionError
  nlinarith only [hd,h₁,h₂,hHigh,hh]

def widthError (k t : ℕ) := 2*((k-1).choose (t+1))*(t+1)

theorem width_upper_debit (ht : 1≤t) (hk : t+2≤k) (hz : 0<z) (hN : 8*k*z≤nV) :
    let hi := nV/k+1+z
    let m := nV/k
    (k-1).choose (t+1)*hi^(t+1) ≤ (k-1).choose (t+1)*m^(t+1)+widthError k t*z*nV^t := by
  dsimp only
  have hP := padded_widths (V:=V) hz (by omega : 3≤k) hN
  have hpos : 0<nV := by
    have hh := Nat.mul_pos (show 0<8*k by omega) hz
    exact hh.trans_le hN
  have hView := pow_orbit hpos hP.2 (Nat.div_le_self nV k) (show nV/k+1+z≤nV/k+2*z by omega) t
  have hh := Nat.mul_le_mul_left ((k-1).choose (t+1)) hView
  unfold widthError
  nlinarith only [hh]

theorem width_lower_debit (hN : 0<nV) :
    (nV/k)^(t+1) ≤ (nV/k-z)^(t+1)+(t+1)*z*nV^t := by
  exact pow_orbit hN (Nat.div_le_self _ _) ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
    (show nV/k ≤ nV/k-z+z by omega) t


end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {S P Z : Finset V} {D U B : Finset W}
variable {x y z : V} {a b d : W} {k r : ℕ}

theorem combine_prescribed (e : D ≃ S) (f : ↥((univ : Finset W) \ D) ≃ P) (hd : Disjoint S P)
    (hU : U ⊆ (univ : Finset W) \ D) (hZ : Z ⊆ P) (hc : U.card=Z.card) :
    ∃ g : W ↪ V, (∀ w (hw : w ∈ D), g w=(e ⟨w,hw⟩).val) ∧
      D.map g=S ∧ ((univ : Finset W) \ D).map g=P ∧ U.map g=Z := by
  let A := (univ : Finset W) \ D
  let U' := U.subtype (· ∈ A)
  let Z' := Z.subtype (· ∈ P)
  have huM := subtype_map_of_mem hU
  have hzM := subtype_map_of_mem hZ
  change U'.map (Function.Embedding.subtype (· ∈ A))=U at huM
  change Z'.map (Function.Embedding.subtype (· ∈ P))=Z at hzM
  have hs : (U'.map f.toEmbedding).card=Z'.card := by
    have h₁ := congrArg Finset.card huM
    have h₂ := congrArg Finset.card hzM
    simp only [card_map] at h₁ h₂ ⊢
    omega
  obtain ⟨p,hp⟩ := maps_finset hs
  let f' := f.trans p
  have hp' : U'.map f'.toEmbedding=Z' := by
    change U'.map (f.toEmbedding.trans p.toEmbedding)=Z'
    rwa [← map_map]
  obtain ⟨g,ge,gf,hD,hP⟩ := combine_on e f' hd
  refine ⟨g,ge,hD,hP,?_⟩
  rw [← hzM,← hp',map_map,← huM,map_map]
  congr 1
  ext u
  exact gf u.val u.property

theorem triple_pair_options (h : B.card=2) (hB : B ⊆ ({a,b,d} : Finset W)) :
    B={a,b} ∨ B={b,d} ∨ B={a,d} := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  have hi := hB (mem_insert_self i ({j} : Finset W))
  have hj := hB (mem_insert_of_mem (mem_singleton_self j))
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | contradiction | simp [Finset.pair_comm]

theorem three_bijection (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ e : ↥({a,b,d} : Finset W) ≃ ↥({x,y,z} : Finset V),
      (e ⟨a,by simp⟩).val=x ∧ (e ⟨b,by simp⟩).val=y ∧ (e ⟨d,by simp⟩).val=z := by
  let A : Finset W := {a,b,d}
  let B : Finset V := {x,y,z}
  let f (w : A) : B := ⟨if w.val=a then x else if w.val=b then y else z, by split_ifs <;> simp [B]⟩
  have hTa : (f ⟨a,by simp [A]⟩).val=x := by simp [f]
  have hTb : (f ⟨b,by simp [A]⟩).val=y := by simp [f,hab.symm]
  have hTd : (f ⟨d,by simp [A]⟩).val=z := by simp [f,had.symm,hbd.symm]
  have hF : Function.Surjective f := by
    intro v
    have hv := v.property
    simp only [B,mem_insert,mem_singleton] at hv
    rcases hv with hv|hv|hv
    · exact ⟨⟨a,by simp [A]⟩,Subtype.ext (hTa.trans hv.symm)⟩
    · exact ⟨⟨b,by simp [A]⟩,Subtype.ext (hTb.trans hv.symm)⟩
    exact ⟨⟨d,by simp [A]⟩,Subtype.ext (hTd.trans hv.symm)⟩
  have hA : A.card=3 := by
    rw [show A=insert a {b,d} by rfl,card_insert_of_notMem (by simp [hab,had]),card_pair hbd]
  have hB : B.card=3 := by
    rw [show B=insert x {y,z} by rfl,card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz]
  have he : Fintype.card A=Fintype.card B := by simp [hA,hB]
  refine ⟨Equiv.ofBijective f ⟨(Fintype.bijective_iff_surjective_and_card _).mpr ⟨hF,he⟩ |>.1,hF⟩,hTa,hTb,hTd⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {P S E₁ E₂ E₃ Z : Finset V}
variable {x y z : V} {a b d : W} {k r : ℕ}

structure PanelSeed (H : Graph V) (S P Q E : Finset V) : Prop where
  edge : E ∈ H
  fixed_pair : E ∩ S = Q
  free_away : Disjoint E P

theorem panel_seed_ground {P Q E : Finset V} {g : W ↪ V} {D : Finset W}
    (hD : D.map g=S) (hP : ((univ : Finset W) \ D).map g=P)
    (hSeed : PanelSeed H S P Q E) : E ∩ Ground g=Q := by
  have hG : Ground g=S∪P := by
    rw [← hD,← hP,← map_union,union_sdiff_of_subset (subset_univ _)]
    rfl
  rw [hG,inter_union_distrib_left,hSeed.fixed_pair,disjoint_iff_inter_eq_empty.mp hSeed.free_away,union_empty]

theorem bridge_finish (hu : Uniform H r) (hJ : Uniform J r) (hr : 3≤r)
    (hW : Fintype.card W=k+1) (hab : a≠b) (hbd : b≠d) (had : a≠d) {g : W ↪ V}
    (ga : g a=x) (gb : g b=y) (gd : g d=z)
    (hP : ((univ : Finset W) \ {a,b,d}).map g=P)
    (hGuide : PanelFor H k r {x,y,z} P)
    (hCore : ∀ T ∈ J, 2≤(T ∩ ({a,b,d} : Finset W)).card → T.map g ∈ H)
    (h₁ : PanelSeed H {x,y,z} P {x,y} E₁) (h₂ : PanelSeed H {x,y,z} P {y,z} E₂)
    (h₃ : ({a,d} : Finset W) ∈ pairsToFill J → PanelSeed H {x,y,z} P {x,z} E₃)
    (h₁₂ : E₁ ∩ E₂ ⊆ {x,y,z}) (h₁₃ : E₁ ∩ E₃ ⊆ {x,y,z}) (h₂₃ : E₂ ∩ E₃ ⊆ {x,y,z}) :
    copy J H := by
  let D : Finset W := {a,b,d}
  let L := (D.powersetCard 2) ∩ pairsToFill J
  let seed (Q : Finset W) := if Q={a,b} then E₁ else if Q={b,d} then E₂ else E₃
  have hD : D.map g={x,y,z} := by simp [D,ga,gb,gd]
  have hGO : ({x,y,z} : Finset V) ⊆ Ground g := by
    rw [← hD]
    exact map_subset_map.mpr (subset_univ _)
  have hParts (Q) (hQ : Q∈L) : Q={a,b} ∨ Q={b,d} ∨ Q={a,d} :=
    triple_pair_options (mem_powersetCard.mp (mem_inter.mp hQ).1).2
      (mem_powersetCard.mp (mem_inter.mp hQ).1).1
  have hA : ({a,b} : Finset W) ≠ {b,d} := by
    intro h
    have hh : a ∈ ({b,d} : Finset W) := h ▸ mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with he|he
    · exact hab he
    exact had he
  have hB : ({a,d} : Finset W) ≠ {a,b} := by
    intro he
    have hh : d ∈ ({a,b} : Finset W) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at hh
    exact hh.elim had.symm hbd.symm
  have hC : ({a,d} : Finset W) ≠ {b,d} := by
    intro he
    have hh : a ∈ ({b,d} : Finset W) := he ▸ mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at hh
    exact hh.elim hab had
  have hVal (Q) (hQ : Q ∈ L) :
      (Q={a,b} ∧ seed Q=E₁) ∨ (Q={b,d} ∧ seed Q=E₂) ∨ (Q={a,d} ∧ seed Q=E₃) := by
    rcases hParts Q hQ with rfl|rfl|rfl
    · exact Or.inl ⟨rfl,if_pos rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,by simp [seed,hA.symm]⟩)
    exact Or.inr (Or.inr ⟨rfl,by simp [seed,hB,hC]⟩)
  have hf : filled H g L seed := by
    refine ⟨?_,?_⟩
    · intro Q hQ
      rcases hVal Q hQ with ⟨rfl,he⟩|⟨rfl,he⟩|⟨rfl,he⟩
      · rw [he,map_insert,map_singleton,ga,gb]
        exact ⟨h₁.edge,panel_seed_ground hD hP h₁⟩
      · rw [he,map_insert,map_singleton,gb,gd]
        exact ⟨h₂.edge,panel_seed_ground hD hP h₂⟩
      rw [he,map_insert,map_singleton,ga,gd]
      have h₃' := h₃ (mem_inter.mp hQ).2
      exact ⟨h₃'.edge,panel_seed_ground hD hP h₃'⟩
    intro Q hQ R hR hne
    have s₁ : seed {a,b}=E₁ := if_pos rfl
    have s₂ : seed {b,d}=E₂ := by simp [seed,hA.symm]
    have s₃ : seed {a,d}=E₃ := by simp only [seed,if_neg hB,if_neg hC]
    rcases hParts Q hQ with rfl|rfl|rfl <;> rcases hParts R hR with rfl|rfl|rfl <;>
      try contradiction
    · rw [s₁,s₂]; exact h₁₂.trans hGO
    · rw [s₁,s₃]; exact h₁₃.trans hGO
    · rw [s₂,s₁,inter_comm]; exact h₁₂.trans hGO
    · rw [s₂,s₃]; exact h₂₃.trans hGO
    · rw [s₃,s₁,inter_comm]; exact h₁₃.trans hGO
    · rw [s₃,s₂,inter_comm]; exact h₂₃.trans hGO
  refine copy_from_panel hu hJ hr hW hGuide hD hP hCore inter_subset_right ?_ hf
  exact fun Q hQ hQD => mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hQD,all_mem.mp (mem_filter.mp hQ).1⟩,hQ⟩

theorem three_core_shared (had : a≠d)
    (hs₁ : ∀ T∈J, ¬({a,b} : Finset W) ⊆ T) (hs₂ : ∀ T∈J, ¬({b,d} : Finset W) ⊆ T)
    {T : Finset W} (hT : T∈J) (h : 2≤(T ∩ ({a,b,d} : Finset W)).card) :
    T ∩ ({a,b,d} : Finset W) = {a,d} := by
  have hB : b ∉ T := by
    intro hb
    have ha : a ∉ T := fun ha => hs₁ T hT (insert_subset ha (singleton_subset_iff.mpr hb))
    have hd : d ∉ T := fun hd => hs₂ T hT (insert_subset hb (singleton_subset_iff.mpr hd))
    have hsub : T ∩ ({a,b,d} : Finset W) ⊆ {b} := by
      intro w hw
      obtain ⟨hw,hw'⟩ := mem_inter.mp hw
      simp only [mem_insert,mem_singleton] at hw' ⊢
      exact hw'.resolve_left (fun h => ha (h ▸ hw)) |>.resolve_right (fun h => hd (h ▸ hw))
    have hh := card_le_card hsub
    rw [card_singleton] at hh
    omega
  have hsub : T ∩ ({a,b,d} : Finset W) ⊆ {a,d} := by
    intro w hw
    obtain ⟨hw,hw'⟩ := mem_inter.mp hw
    simp only [mem_insert,mem_singleton] at hw' ⊢
    exact hw'.imp_right (fun h => h.resolve_left (fun h => hB (h ▸ hw)))
  exact eq_of_subset_of_card_le hsub (by rwa [card_pair had])

theorem bridge_copy (hu : Uniform H r) (hJ : Uniform J r) (hLin : linearCore J) (hr : 3≤r)
    (hW : Fintype.card W=k+1) (hCard : P.card+3=k+1)
    (hab : a≠b) (hbd : b≠d) (had : a≠d) (hxy : x≠y) (hyz : y≠z) (hxz : x≠z)
    (hs₁ : ∀ T∈J, ¬({a,b} : Finset W) ⊆ T) (hs₂ : ∀ T∈J, ¬({b,d} : Finset W) ⊆ T)
    (hGuide : PanelFor H k r {x,y,z} P)
    (h₁ : PanelSeed H {x,y,z} P {x,y} E₁) (h₂ : PanelSeed H {x,y,z} P {y,z} E₂)
    (hfirst : E₁ ∩ E₂ ⊆ {x,y,z})
    (hZ : ∃ Z ⊆ P, Z.card=r-2 ∧ insert x (insert z Z) ∈ H)
    (hThird : ({a,d} : Finset W) ∈ pairsToFill J →
      ∃ E₃, PanelSeed H {x,y,z} P {x,z} E₃ ∧ E₁ ∩ E₃ ⊆ {x,y,z} ∧ E₂ ∩ E₃ ⊆ {x,y,z}) :
    copy J H := by
  let D : Finset W := {a,b,d}
  obtain ⟨e,ea,eb,ed⟩ := three_bijection hab hbd had hxy hyz hxz
  have hDSize : D.card=3 := by
    rw [show D=insert a {b,d} by rfl,card_insert_of_notMem (by simp [hab,had]),card_pair hbd]
  have hsize : (univ \ D).card=P.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hW,hDSize]
    omega
  let f : ↥((univ : Finset W) \ D) ≃ P := (univ \ D).equivOfCardEq hsize
  by_cases hc : ∃ T ∈ J, ({a,d} : Finset W) ⊆ T
  · obtain ⟨T,hT,hT'⟩ := hc
    have hNo : ({a,d} : Finset W) ∉ pairsToFill J := fun h => (mem_filter.mp h).2 _ hT hT'
    obtain ⟨Z,hZ,hZCard,hZE⟩ := hZ
    let U := T \ D
    have hTD : T ∩ D={a,d} := three_core_shared had hs₁ hs₂ hT
      ((by rw [card_pair had] : 2≤({a,d} : Finset W).card).trans
        (card_le_card (subset_inter hT' (by simp [insert_subset_iff]))))
    have hU : U ⊆ univ \ D := fun w hw => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hw).2⟩
    have hC : U.card=Z.card := by
      have h₅ := card_sdiff_add_card_inter T D
      rw [hTD,card_pair had,hJ _ hT] at h₅
      change U.card+2=r at h₅
      omega
    obtain ⟨g,ge,_,hP,hU'⟩ := combine_prescribed e f hGuide.disjoint hU hZ hC
    have ga := (ge a (by simp)).trans ea
    have gb := (ge b (by simp)).trans eb
    have gd := (ge d (by simp)).trans ed
    refine bridge_finish hu hJ hr hW hab hbd had ga gb gd hP hGuide ?_ h₁ h₂
      (E₃:=∅) (fun h => (hNo h).elim) hfirst (by simp) (by simp)
    intro T' ht' hh
    have hi := three_core_shared had hs₁ hs₂ ht' hh
    have hEq : T'=T := by
      by_contra hn
      have hCap := hLin T' ht' T hT hn
      have h₀ := card_le_card (subset_inter (hi ▸ inter_subset_left) hT')
      rw [card_pair had] at h₀
      omega
    have hSplit : T=({a,d} : Finset W) ∪ U := by
      rw [← hTD]
      ext w
      simp only [U,mem_union,mem_inter,mem_sdiff]
      tauto
    rw [hEq,hSplit,map_union,map_insert,map_singleton,ga,gd,hU',insert_union,singleton_union]
    exact hZE
  · push Not at hc
    have hp : ({a,d} : Finset W) ∈ pairsToFill J :=
      mem_filter.mpr ⟨all_mem.mpr (card_pair had),hc⟩
    obtain ⟨E₃,hE₃,h13,h23⟩ := hThird hp
    obtain ⟨g,ge,_,_,hP⟩ := combine_on e f hGuide.disjoint
    refine bridge_finish hu hJ hr hW hab hbd had ((ge a (by simp)).trans ea)
      ((ge b (by simp)).trans eb) ((ge d (by simp)).trans ed)
      hP hGuide ?_ h₁ h₂ (fun _ => hE₃) hfirst h13 h23
    intro T ht h
    exact (hc T ht ((three_core_shared had hs₁ hs₂ ht h).symm ▸ inter_subset_left)).elim

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2700000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H : Graph V} {x y : V} {k t g m : ℕ} {c : V → Fin k}
variable {C : Finset (Fin k)} {i : Fin k}
local notation "nV" => Fintype.card V

theorem width_in_colors (hi : i ∈ C) : part (onColors C c) c i=part univ c i := by
  ext y
  simp only [part_mem,onColors,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨h.symm ▸ hi,h⟩⟩

theorem trace_part_low (ht : 1≤t) (hi : i∈C) (hC : t+1≤C.card)
    (hm : ∀ i∈C, m≤width c i) (hy : y ∈ part univ c i) :
    m^t ≤ deg (tr (onColors C c) c (t+1)) {y} := by
  let A := C.erase i
  have hA : A.card=C.card-1 := card_erase_of_mem hi
  obtain ⟨L,hL,hLt⟩ := exists_subset_card_eq (s:=A) (n:=t) (by omega)
  let Z := (tr (onColors C c) c t).filter (fun E => E.image c=L)
  let D := (tr (onColors C c) c (t+1)).filter (({y} : Finset V) ⊆ ·)
  have hP := prod_le_prod' (s:=L) (fun j hj => show m≤(part (onColors C c) c j).card from
    (width_in_colors (c:=c) (mem_erase.mp (hL hj)).2).symm ▸ hm _ (mem_erase.mp (hL hj)).2)
  rw [prod_const,hLt,← count_one (onColors C c) c L hLt] at hP
  have hcol : c y=i := (part_mem.mp hy).2
  have hDis (E) (he : E∈Z) : y ∉ E := by
    intro h
    have hm := mem_image_of_mem c h
    rw [(mem_filter.mp he).2,hcol] at hm
    exact (mem_erase.mp (hL hm)).1 rfl
  have hIn : Z.image (insert y) ⊆ D := by
    intro E he
    obtain ⟨T,hT,rfl⟩ := mem_image.mp he
    have hT' := mt.mp (mem_filter.mp hT).1
    refine mem_filter.mpr ⟨mt.mpr ⟨insert_subset (mem_filter.mpr ⟨mem_univ _,hcol.symm ▸ hi⟩) hT'.1,
      by rw [card_insert_of_notMem (hDis _ hT),hT'.2.1],?_⟩,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    intro w hw z hz heq
    have hw' : w=y ∨ w∈T := mem_insert.mp hw
    have hz' : z=y ∨ z∈T := mem_insert.mp hz
    rcases hw' with rfl|hw' <;> rcases hz' with rfl|hz'
    · rfl
    · have hZ : c z ∈ L := (mem_filter.mp hT).2 ▸ mem_image_of_mem c hz'
      exact ((mem_erase.mp (hL hZ)).1 (heq.symm.trans hcol)).elim
    · have hZ : c w ∈ L := (mem_filter.mp hT).2 ▸ mem_image_of_mem c hw'
      exact ((mem_erase.mp (hL hZ)).1 (heq.trans hcol)).elim
    exact hT'.2.2 hw' hz' heq
  have hInj : Set.InjOn (insert y) (Z : Set (Finset V)) := by
    intro E hE F hF h
    have hh := congrArg (·.erase y) h
    change (insert y E).erase y = (insert y F).erase y at hh
    rwa [erase_insert (hDis _ hE),erase_insert (hDis _ hF)] at hh
  have hd := card_le_card hIn
  rw [card_image_of_injOn hInj] at hd
  exact hP.trans hd

theorem trace_missing_debit (hc : c x ∉ C) :
    (missingTrace H C c (t+2) x).card ≤ deg (tr univ c (t+2) \ H) {x} := by
  rw [← family_card]
  apply card_le_card
  intro E he
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
  have hM := mt.mp h₁
  have hn : x ∉ E := fun h => hc (mem_filter.mp (hM.1 h)).2
  have hcol : c x ∉ (onColors C c).image c := by
    intro h
    obtain ⟨y,hy,heq⟩ := mem_image.mp h
    exact hc (heq ▸ (mem_filter.mp hy).2)
  refine mem_family.mpr ⟨hn,mem_sdiff.mpr ⟨?_,fun h => h₂ (mem_family.mpr ⟨hn,h⟩)⟩⟩
  exact addone (U:=onColors C c) (by simpa only [Nat.add_sub_cancel] using h₁) (mem_univ _) (subset_univ _) hcol

theorem trace_missing_degree (hi : i ∈ C) (hy : y ∈ part univ c i) (hc : c x ∉ C)
    (hWeak : y ∉ friends H k (t+2) x) (hm : m^t ≤ deg (tr (onColors C c) c (t+1)) {y}) :
    m^t ≤ deg (missingTrace H C c (t+2) x) {y} + reserve k (t+2)*nV^(t-1) := by
  let T := tr (onColors C c) c (t+1)
  let L := family H x
  let X := (T ∩ L).filter (({y} : Finset V) ⊆ ·)
  let Y := (T \ L).filter (({y} : Finset V) ⊆ ·)
  have hxy : y ≠ x := by
    intro h
    subst y
    exact hc ((part_mem.mp hy).2.symm ▸ hi)
  have hr : ¬ rich H k (t+2) {x,y} := fun h => hWeak (friend_mem.mpr ⟨hxy,h⟩)
  have hs : X.image (insert x) ⊆ H.filter (({x,y} : Finset V) ⊆ ·) := by
    intro E he
    obtain ⟨T,hT,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(mem_family.mp (mem_inter.mp (mem_filter.mp hT).1).2).2,
      insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
        (mem_insert_of_mem (singleton_subset_iff.mp (mem_filter.mp hT).2)))⟩
  have hInj : Set.InjOn (insert x) (X : Set (Finset V)) := by
    intro E hE F hF h
    have hh := congrArg (·.erase x) h
    change (insert x E).erase x = (insert x F).erase x at hh
    rwa [erase_insert (mem_family.mp (mem_inter.mp (mem_filter.mp hE).1).2).1,
      erase_insert (mem_family.mp (mem_inter.mp (mem_filter.mp hF).1).2).1] at hh
  have hcap := card_le_card hs
  rw [card_image_of_injOn hInj] at hcap
  have hcap' : X.card ≤ reserve k (t+2)*nV^(t-1) :=
    hcap.trans (Nat.le_of_not_gt (by simpa only [rich,show t+2-3=t-1 by omega] using hr))
  have hsub : T.filter (({y} : Finset V) ⊆ ·) ⊆ X∪Y := by
    intro E he
    obtain ⟨ht,hy⟩ := mem_filter.mp he
    by_cases hl : E ∈ L
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨ht,hl⟩,hy⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,hl⟩,hy⟩)
  have h₀ := (card_le_card hsub).trans (card_union_le X Y)
  change m^t ≤ (T.filter (({y} : Finset V) ⊆ ·)).card at hm
  change m^t ≤ Y.card+reserve k (t+2)*nV^(t-1)
  omega

theorem light_part_count (ht : 1≤t) (hi : i∈C) (hC : t+1≤C.card) (hc : c x ∉ C)
    (hm : ∀ i∈C, m≤width c i)
    (hl : 2*(reserve k (t+2)*nV^(t-1)) ≤ m^t) :
    (part univ c i \ friends H k (t+2) x).card*m^t ≤ 2*(missingTrace H C c (t+2) x).card := by
  let B := part univ c i \ friends H k (t+2) x
  let G := missingTrace H C c (t+2) x
  let D (y : V) := G.filter (({y} : Finset V) ⊆ ·)
  have hdis : (↑B : Set V).PairwiseDisjoint D := by
    intro y hy z hz hne
    apply disjoint_left.mpr
    intro T hy' hz'
    have hTy := singleton_subset_iff.mp (mem_filter.mp hy').2
    have hTz := singleton_subset_iff.mp (mem_filter.mp hz').2
    have hIn := (mt.mp (mem_sdiff.mp (mem_filter.mp hy').1).1).2.2
    exact hne (hIn hTy hTz ((part_mem.mp (mem_sdiff.mp hy).1).2.trans (part_mem.mp (mem_sdiff.mp hz).1).2.symm))
  have hsum : (∑ y∈B, (D y).card) ≤ G.card := by
    rw [← card_biUnion hdis]
    exact card_le_card (fun T ht => by obtain ⟨y,hy,hT⟩ := mem_biUnion.mp ht; exact (mem_filter.mp hT).1)
  have hOne (y) (hy : y ∈ B) : m^t ≤ 2*(D y).card := by
    obtain ⟨hy',hn⟩ := mem_sdiff.mp hy
    have h₁ := trace_missing_degree hi hy' hc hn (trace_part_low ht hi hC hm hy')
    change m^t ≤ (D y).card+reserve k (t+2)*nV^(t-1) at h₁
    omega
  have h := sum_le_sum hOne
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left 2 hsum)

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {a b : W}
variable {k t z : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

structure PreparedLinear (H : Graph V) (c : V → Fin k) (t z : ℕ) : Prop where
  z_pos : 0<z
  large : 8*k*z≤nV
  reserve_le : reserve k (t+2) ≤ z
  size_le : t+2≤z
  width_low : ∀ i, nV/k-z≤width c i
  width_high : ∀ i, width c i≤nV/k+1+z
  shortfall_bound : shortfall H c (t+2) ≤ 3*z*nV^(t+1)
  added_small : ∀ x, deg (H \ tr univ c (t+2)) {x} ≤ 3*z*nV^t
  own_small : ∀ x, (part (friends H k (t+2) x) c (c x)).card≤2*z

theorem prepare_linear (hP : CorePair J k t a b) (hA : deg J {a}≤1)
    (ht : 1≤t) (hk : t+2<k) (hOrd : TuranEventually J k t) (hSt : Stable (forbid J) k t)
    (M : ℕ) :
    ∃ N, ∀ (V : Type) [Fintype V] [DecidableEq V], ∀ (H : Graph V), N≤Fintype.card V →
      Uniform H (t+2) → ¬copy J H →
      turan k (t+2) (Fintype.card V) ≤ H.card + lead k t (Fintype.card V) +
        (smallError k t+(t+1))*(Fintype.card V)^t →
      ∃ (c : V → Fin k) (z : ℕ), PreparedLinear H c t z ∧ M*z≤Fintype.card V ∧ deletionError k t≤z := by
  let R := reserve k (t+2)
  let P := (2*k)^(t+1)
  let F := rate k t*(2*k)^k
  let L := 8*k+M+4*P*(2+4*F)+4*P+1
  let B := 4*(2*L)^(k-t)*k.choose (t+1)
  let U := 8*L*16*P*(t+2)
  let Z := U+2*B+4*L+1
  let e := smallError k t+(t+1)
  let e₀ := deletionError k t
  have hL : 0<L := by unfold L; omega
  obtain ⟨N₀,hOrd⟩ := hOrd
  obtain ⟨D,N₁,hD,hSt⟩ := hSt Z (by unfold Z; omega)
  refine ⟨N₀+3+N₁+L*(4*R+t+4+e₀)+2*B*R+D*(rate k t+e)+4*P*e₀,?_⟩
  intro V _ _ H hN hu hf hHigh
  let nV' := Fintype.card V
  have hN₀ : N₀≤nV'-3 := by omega
  have hN₁ : N₁≤nV' := by omega
  have hN₂ : L*(4*R+t+4+e₀)≤nV' := by omega
  have hN₃ : 2*B*R≤nV' := by omega
  let z := nV'/L
  have hz₁ : 4*R+t+4+e₀≤z := (Nat.le_div_iff_mul_le hL).mpr (by rw [mul_comm]; exact hN₂)
  have hz : 0<z := by omega
  have hn₀ : 0<nV' := lt_of_lt_of_le (by positivity : 0<L*(4*R+t+4+e₀)) hN₂
  have hn₁ : L*z≤nV' := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hn₂ : nV'≤2*L*z := by
    have h := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self z)
    have h' := Nat.mul_le_mul_right L (show z+1≤2*z by omega)
    nlinarith only [h,h']
  have hSt' : D*turan k (t+2) nV' ≤ D*H.card+nV'^(t+2) := by
    have h₁ := Nat.mul_le_mul_left D hHigh
    have h₂ := Nat.mul_le_mul_right (nV'^(t+1)) (show D*(rate k t+e)≤nV' by omega)
    have h₃ := Nat.pow_le_pow_left (Nat.div_le_self nV' k) (t+1)
    have h₄ := Nat.mul_le_mul_left (D*rate k t) h₃
    have h₅ := Nat.mul_le_mul_left (D*e)
      (Nat.pow_le_pow_right (by omega : 0<nV') (show t≤t+1 by omega))
    unfold lead at h₁
    change D*turan k (t+2) nV' ≤ D*(H.card+rate k t*(nV'/k)^(t+1)+e*nV'^t) at h₁
    rw [← pow_succ',show t+1+1=t+2 by omega] at h₂
    nlinarith only [h₁,h₂,h₄,h₅]
  obtain ⟨G,⟨c,rfl,hc⟩,hDist⟩ := hSt V H hN₁ hu hf hSt'
  let T := tr (univ : Finset V) c (t+2)
  let d := dist H T
  change Z*d ≤ nV'^(t+2) at hDist
  have hzD : 2*d ≤ z*nV'^(t+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*L by positivity)
    have h₁ := Nat.mul_le_mul_right d (show 4*L ≤ Z by unfold Z; omega)
    have h₂ := Nat.mul_le_mul_right (nV'^(t+1)) hn₂
    rw [← pow_succ',show t+1+1=t+2 by omega] at h₂
    nlinarith only [h₁,h₂,hDist]
  have hzDist : d+R*nV'^(t+1) ≤ z*nV'^(t+1) := by
    have h := Nat.mul_le_mul_right (nV'^(t+1)) (show 2*R ≤ z by omega)
    nlinarith only [hzD,h]
  have hGap := shortfall_bound (H:=H) (c:=c) ht
  have hBad : 2*((univ \ typical H c t).card+R) ≤ z := by
    have h₀ := Nat.mul_le_mul_left U (show (T \ H).card ≤ d by unfold d dist; omega)
    have h₁ := Nat.mul_le_mul_right d (show U ≤ Z by unfold Z; omega)
    have h₂ : U*(T \ H).card ≤ nV'^(t+2) := by linarith only [h₀,h₁,hDist]
    have h₃ := typical_size (H:=H) (c:=c) hn₀ L h₂
    have h₄ : 4*(univ \ typical H c t).card ≤ z := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2*L by positivity)
      nlinarith only [h₃,hn₂]
    omega
  have hReps : 4*shortfall H c (t+2)*nV'^(k-(t+2))*k.choose (t+1) ≤ z*nV'^t*z^(k-(t+1)) := by
    apply scale_representatives hk.le (show 0<2*L by positivity) hn₂
    have h₁ := Nat.mul_le_mul_right d (show 2*B ≤ Z by unfold Z; omega)
    have h₂ := Nat.mul_le_mul_right (nV'^(t+1)) hN₃
    rw [← pow_succ',show t+1+1=t+2 by omega] at h₂
    change B*shortfall H c (t+2) ≤ nV'^(t+2)
    change shortfall H c (t+2) ≤ d+R*nV'^(t+1) at hGap
    have h₃ := Nat.mul_le_mul_left (2*B) hGap
    nlinarith only [h₁,h₂,h₃,hDist]
  have hPad : 8*k*z ≤ nV' := (Nat.mul_le_mul_right _ (by unfold L; omega)).trans hn₁
  have hClean : cleanWithin H (typical H c t) c := by
    apply typical_clean hu hP hf ht hk.le (D:=z) (lo:=nV'/k)
      (fun i => (balanced_width (by omega) hc i).1) hn₀
    · exact (padded_widths (V:=V) hz (by omega) hPad).1.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · exact hGap.trans hzDist
    have hFee : pairFee k t z ≤ (2+4*F)*z := by
      apply (show pairFee k t z ≤ pairFee k t (3*z) from by
        unfold pairFee
        gcongr
        omega).trans
      exact debit_pair_fee (by omega : R ≤ z) (by omega)
    have hCap := Nat.mul_le_mul_right z (show 4*P*(2+4*F) ≤ L by unfold L; omega)
    rw [mul_assoc] at hCap
    exact (Nat.mul_le_mul_left _ hFee).trans (hCap.trans hn₁)

  have hMin (x : V) : z*nV'^t < deg H {x} := by
    have hDeg := near_top_sum hu hf ht hk.le (fun m hm => (hOrd m (hN₀.trans hm)).le) hHigh
      (U:={x}) (by simp)
    rw [card_singleton,one_mul,sum_singleton,lead,rate_eq_sub hk.le,add_mul] at hDeg
    have hZ : 4*P*z≤nV' := (Nat.mul_le_mul_right _ (by unfold L; omega)).trans hn₁
    have hE : 4*P*e₀≤nV' := by omega
    have hh := Nat.mul_le_mul_right (nV'^t) (show 2*P*(z+e₀)≤nV' by nlinarith only [hZ,hE])
    rw [← pow_succ'] at hh
    have hLo := (padded_widths (V:=V) hz (by omega : 3≤k) hPad).1.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hPow := (Nat.pow_le_pow_left hLo (t+1)).trans_eq (mul_pow _ _ _)
    have hC : 1≤(k-2).choose (t+1) := Nat.choose_pos (by omega)
    have hC' := Nat.le_mul_of_pos_left ((nV'/k)^(t+1)) hC
    have hPrec := Nat.mul_le_mul_left P hC'
    have hNorm := Nat.mul_le_mul_left P hDeg
    have hPowPos := pow_pos hn₀ (t+1)
    have h₂ : P*(z*nV'^t) < P*deg H {x} := by
      change nV'^(t+1)≤P*(nV'/k)^(t+1) at hPow
      change 2*P*(z+e₀)*nV'^t≤nV'^(t+1) at hh
      change P*(rate k t*(nV'/k)^(t+1)+(k-2).choose (t+1)*(nV'/k)^(t+1)) ≤
        P*(deg H {x}+rate k t*(nV'/k)^(t+1)+e₀*nV'^t) at hNorm
      nlinarith only [hh,hPow,hPrec,hNorm,hPowPos]
    exact Nat.lt_of_mul_lt_mul_left h₂
  obtain ⟨f,hf₁,hf₂,hf₃⟩ := recolor_sparse hu hP.uniform hP.card_ground hf ht hk.le hA hClean hz hBad hReps hMin
  have hw₀ (i : Fin k) : nV'/k-z≤width f i := by
    have hh := (balanced_width (by omega) hc i).1
    change nV'/k ≤ width c i at hh
    have hh' := width_change (c:=f) (f:=c) (fun x hx => (hf₁ x hx).symm) i
    change 2*((univ \ typical H c t).card+R) ≤ z at hBad
    omega
  have hw₁ (i : Fin k) : width f i≤nV'/k+1+z := by
    have hh := (balanced_width (by omega) hc i).2
    change width c i ≤ nV'/k+1 at hh
    have hh' := width_change hf₁ i
    change 2*((univ \ typical H c t).card+R) ≤ z at hBad
    omega
  have hSF : shortfall H f (t+2)≤3*z*nV'^(t+1) := by
    have h := shortfall_bound (H:=H) (c:=f) ht
    have h' := dist_triangle H (tr univ c (t+2)) (tr univ f (t+2))
    have he := edit_cap c f (show 1 ≤ t+2 by omega)
    rw [show t+2-1=t+1 by omega] at he
    have hM : (moved c f).card≤z := (move_bound hf₁).trans (by
      change 2*((univ \ typical H c t).card+R)≤z at hBad
      omega)
    nlinarith only [h,h',he,hzDist,Nat.mul_le_mul_right (2*nV'^(t+1)) hM]
  have hExtra (x : V) : deg (H \ tr univ f (t+2)) {x}≤3*z*nV'^t := by
    apply (extra_degree hu ht hf₂ x).trans
    apply Nat.mul_le_mul_right
    have h := hf₃ x
    change 2*((univ \ typical H c t).card+R)≤z at hBad
    change (univ \ typical H c t).card+(part ((typical H c t) ∩ friends H k (t+2) x) f (f x)).card+R≤3*z
    omega
  have hF (x : V) : (part (friends H k (t+2) x) f (f x)).card≤2*z := by
    have hSub : part (friends H k (t+2) x) f (f x) ⊆
        part (typical H c t ∩ friends H k (t+2) x) f (f x) ∪ (univ \ typical H c t) := by
      intro v hv
      obtain ⟨hv,he⟩ := part_mem.mp hv
      by_cases h : v∈typical H c t
      · exact mem_union_left _ (part_mem.mpr ⟨mem_inter.mpr ⟨h,hv⟩,he⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    have hh := (card_le_card hSub).trans (card_union_le _ _)
    have hh' := hf₃ x
    change 2*((univ \ typical H c t).card+R)≤z at hBad
    omega
  exact ⟨f,z,⟨hz,hPad,by omega,by omega,hw₀,hw₁,hSF,hExtra,hF⟩,
    (Nat.mul_le_mul_right _ (show M≤L by unfold L; omega)).trans hn₁,by omega⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {a b : W} {E : Finset V} {x y u : V}
variable {k t z M : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

def topDegree (k t n : ℕ) := (k-1).choose (t+1)*(n/k)^(t+1)
def vertexFee (k t : ℕ) := widthError k t+3
def conflictFee (k t : ℕ) :=
  2*vertexFee k t+2+4*(rate k t*(2*k)^k)+rate k t*(t+1)

theorem PreparedLinear.positive (p : PreparedLinear H c t z) (hk : t+2≤k) : 0<nV :=
  (Nat.mul_pos (show 0<8*k by omega) p.z_pos).trans_le p.large

theorem PreparedLinear.degree_ceiling (p : PreparedLinear H c t z) (ht : 1≤t) (hk : t+2≤k) (x : V) :
    deg H {x} ≤ topDegree k t nV+vertexFee k t*z*nV^t := by
  have h₁ := degree_compare H (tr univ c (t+2)) x
  have h₂ := template_degree (t:=t) p.width_high x
  have h₃ := width_upper_debit ht hk p.z_pos p.large
  have h₄ := p.added_small x
  unfold topDegree vertexFee
  nlinarith only [h₁,h₂,h₃,h₄,Nat.zero_le (deg (tr univ c (t+2) \ H) {x})]

theorem PreparedLinear.deficit (p : PreparedLinear H c t z) (ht : 1≤t) (hk : t+2≤k) (x : V)
    {G : ℕ} (hDeg : topDegree k t nV ≤ deg H {x}+G*nV^t) :
    deg (tr univ c (t+2) \ H) {x} ≤ (vertexFee k t*z+G)*nV^t := by
  have h₁ := degree_compare H (tr univ c (t+2)) x
  have h₂ := template_degree (t:=t) p.width_high x
  have h₃ := width_upper_debit ht hk p.z_pos p.large
  have h₄ := p.added_small x
  unfold topDegree at hDeg
  unfold vertexFee
  nlinarith only [h₁,h₂,h₃,h₄,hDeg]

theorem PreparedLinear.conflict_bound (p : PreparedLinear H c t z)
    (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2≤k) (he : E∈H) (hx : x∈E) (hy : y∈E) (hn : x≠y) (hxy : c x=c y) :
    deg H {x}+deg H {y}+lead k t nV ≤ 2*topDegree k t nV+conflictFee k t*z*nV^t := by
  have hPad := padded_widths (V:=V) p.z_pos (by omega : 3≤k) p.large
  have hCh := charged_degrees hu hP hf ht hk he hx hy hn hxy p.width_low p.width_high p.shortfall_bound
    hPad.1 (p.added_small x) (p.added_small y)
  have hU := Nat.mul_le_mul_left (2*((k-1).choose (t+1)))
    (pow_orbit (p.positive hk) hPad.2 (Nat.div_le_self nV k) (show nV/k+1+z≤nV/k+2*z by have := p.z_pos; omega) t)
  have hD := Nat.mul_le_mul_left (rate k t)
    (width_lower_debit (k:=k) (z:=z) (t:=t) (p.positive hk))
  have hFee := Nat.mul_le_mul_right (nV^t) (debit_pair_fee p.reserve_le p.size_le)
  unfold conflictFee vertexFee widthError lead topDegree
  nlinarith only [hCh,hU,hD,hFee]

theorem PreparedLinear.outside_conflict_high (p : PreparedLinear H c t z)
    (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2≤k) (he : E∈H) (hx : x∈E) (hy : y∈E) (hn : x≠y) (hxy : c x=c y)
    (hOrd : ∀ m≥nV-3, ex (t+2) m (forbid J) ≤ turan k (t+2) m)
    (hHigh : turan k (t+2) nV ≤ H.card + lead k t nV + (smallError k t+(t+1))*nV^t)
    (hErr : deletionError k t≤z) (hx' : u≠x) (hy' : u≠y) :
    topDegree k t nV ≤ deg H {u}+(conflictFee k t+1)*z*nV^t := by
  have hU : u ∉ ({x,y} : Finset V) := by simp [hx',hy']
  have hSum := near_top_sum hu hf ht hk hOrd hHigh (U:=insert u {x,y}) (by
    rw [card_insert_of_notMem hU,card_pair hn])
  rw [card_insert_of_notMem hU,card_pair hn,sum_insert hU,sum_pair hn] at hSum
  have hPen := p.conflict_bound hu hP hf ht hk he hx hy hn hxy
  have hE := Nat.mul_le_mul_right (nV^t) hErr
  unfold topDegree at hPen ⊢
  nlinarith only [hSum,hPen,hE]

theorem PreparedLinear.conflict_not_both_high (p : PreparedLinear H c t z)
    (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2≤k) (he : E∈H) (hx : x∈E) (hy : y∈E) (hn : x≠y) (hxy : c x=c y)
    {B : ℕ} (h₁ : topDegree k t nV≤deg H {x}+B*nV^t) (h₂ : topDegree k t nV≤deg H {y}+B*nV^t)
    (hTiny : (2*k)^(t+1)*(2*B+conflictFee k t*z)<nV) : False := by
  have hCh := p.conflict_bound hu hP hf ht hk he hx hy hn hxy
  have hSmall : lead k t nV ≤ (2*B+conflictFee k t*z)*nV^t := by nlinarith only [hCh,h₁,h₂]
  have hPow := Nat.mul_lt_mul_of_pos_right hTiny (pow_pos (p.positive hk) t)
  rw [← pow_succ'] at hPow
  have hPad := (padded_widths (V:=V) p.z_pos (by omega : 3≤k) p.large).1.trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hL := (Nat.pow_le_pow_left hPad (t+1)).trans_eq (mul_pow _ _ _)
  have hC : 1≤rate k t := Nat.choose_pos (by omega)
  have hCL := Nat.mul_le_mul_left ((2*k)^(t+1)) (Nat.le_mul_of_pos_left ((nV/k)^(t+1)) hC)
  unfold lead at hSmall
  nlinarith only [hL,hCL,hPow,Nat.mul_le_mul_left ((2*k)^(t+1)) hSmall]

theorem PreparedLinear.common_small (p : PreparedLinear H c t z)
    (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2<k) (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (he : E∈H) (hx : x∈E) (hy : y∈E) (hn : x≠y) (hxy : c x=c y)
    (hOrd : ∀ m≥nV-3, ex (t+2) m (forbid J) ≤ turan k (t+2) m)
    (hHigh : turan k (t+2) nV ≤ H.card + lead k t nV + (smallError k t+(t+1))*nV^t)
    (hErr : deletionError k t≤z) {g : ℕ} (hg : nV≤M*g) (hw : g≤nV/k-z)
    (hTiny : (2*k)^(t+1)*(M^k*(2*vertexFee k t + 1 + 2+
        4*((k-1).choose (t+1)*(2*k)^k) + rate k t*(t+1)))*z < nV) :
    ∃ i ≠ c x, (part (friends H k (t+2) x ∩ friends H k (t+2) y) c i).card<g := by
  by_contra! hFail
  let lo := nV/k-z
  let T := (k-1).choose (t+1)
  let C := rate k t
  let dx := deg (tr univ c (t+2) \ H) {x}
  let dy := deg (tr univ c (t+2) \ H) {y}
  have hWidth (i : Fin k) : g≤(part (commonPool H c t x y) c i).card := by
    by_cases hi : i=c x
    · exact hw.trans ((p.width_low i).trans (card_le_card (fun v hv => part_mem.mpr
        ⟨mem_union_left _ (hi ▸ hv),(part_mem.mp hv).2⟩)))
    exact (hFail i hi).trans (card_le_card (fun v hv => part_mem.mpr
      ⟨mem_union_right _ (part_mem.mp hv).1,(part_mem.mp hv).2⟩))
  have hPad := padded_widths (V:=V) p.z_pos (by omega : 3≤k) p.large
  have hCh := core_strong_fee hu hP hf ht hk.le hA hB he hx hy hn hxy p.width_low
    p.shortfall_bound hPad.1 hg hWidth
  have hSum := near_top_sum hu hf ht hk.le hOrd hHigh (U:={x,y}) (by rw [card_pair hn]; decide)
  rw [card_pair hn,sum_pair hn] at hSum
  have hE := Nat.mul_le_mul_right (nV^t) hErr
  have hD₁ := degree_compare H (tr univ c (t+2)) x
  have hD₂ := degree_compare H (tr univ c (t+2)) y
  have hU₁ := template_degree (t:=t) p.width_high x
  have hU₂ := template_degree (t:=t) p.width_high y
  have hUp := width_upper_debit ht hk.le p.z_pos p.large
  have hDX := p.added_small x
  have hDY := p.added_small y
  have hD : dx+dy ≤ C*(nV/k)^(t+1)+(2*vertexFee k t+1)*z*nV^t := by
    change deg H {x}+dx=deg (tr univ c (t+2)) {x}+_ at hD₁
    change deg H {y}+dy=deg (tr univ c (t+2)) {y}+_ at hD₂
    change 2*(T*(nV/k)^(t+1)) ≤ deg H {x}+deg H {y}+C*(nV/k)^(t+1)+_ at hSum
    unfold vertexFee
    nlinarith only [hD₁,hD₂,hU₁,hU₂,hDX,hDY,hUp,hSum,hE]
  have hwD := Nat.mul_le_mul_left C (width_lower_debit (k:=k) (z:=z) (t:=t) (p.positive hk.le))
  have hFee := Nat.mul_le_mul_right (nV^t) (strongFee_large p.reserve_le p.size_le)
  have hSum' : (k-2).choose (t+1)*lo^(t+1) ≤
      M^k*(2*vertexFee k t+1+2+4*(T*(2*k)^k)+C*(t+1))*z*nV^t := by
    have hDd := Nat.mul_le_mul_left (M^k) hD
    have hwDd := Nat.mul_le_mul_left (M^k) hwD
    have hF := Nat.mul_le_mul_left (M^k) hFee
    change M^k*(C*lo^(t+1))+(k-2).choose (t+1)*lo^(t+1) ≤
      M^k*(dx+dy+strongFee k t (3*z)*nV^t) at hCh
    change M^k*(C*(nV/k)^(t+1))≤M^k*(C*(lo^(t+1)+(t+1)*z*nV^t)) at hwDd
    change M^k*(strongFee k t (3*z)*nV^t)≤M^k*((2+4*(T*(2*k)^k))*z*nV^t) at hF
    nlinarith only [hDd,hwDd,hF,hCh]
  have hgT := Nat.mul_lt_mul_of_pos_right hTiny (pow_pos (p.positive hk.le) t)
  rw [← pow_succ'] at hgT
  have hPower := (Nat.pow_le_pow_left hPad.1 (t+1)).trans_eq (mul_pow _ _ _)
  have hChoose : 1≤(k-2).choose (t+1) := Nat.choose_pos (by omega)
  have hPow := Nat.mul_le_mul_left ((2*k)^(t+1)) (Nat.le_mul_of_pos_left (lo^(t+1)) hChoose)
  change nV^(t+1)≤(2*k)^(t+1)*lo^(t+1) at hPower
  change (2*k)^(t+1)*(M^k*(2*vertexFee k t+1+2+4*(T*(2*k)^k)+C*(t+1)))*z*nV^t<nV^(t+1) at hgT
  nlinarith only [hPow,hPower,hgT,Nat.mul_le_mul_left ((2*k)^(t+1)) hSum']

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H X : Graph V} {S B : Finset V}
variable {k t z L j : ℕ} {c : V → Fin k}
local notation "nV" => Fintype.card V

def deckScale (k : ℕ) := 4*k^k*(2*k)^k

theorem prepared_panel_over (p : PreparedLinear H c t z) (ht : 1≤t) (hk : t+2≤k) (hj : j≤k)
    (C : Finset (Fin k)) (hS : S⊆B) (hS' : S.card≤t+2)
    (hX : X ⊆ tr (onColors C c) c j)
    (hBig : (nV/k-z)^j ≤ 4*X.card)
    (hTrace : ∀ x ∈ S, (missingTrace H C c (t+2) x).card≤L*nV^t)
    (hLight : ∀ x ∈ S, (onColors C c \ friends H k (t+2) x).card≤L)
    (hScale : deckScale k*(3*z+2*(t+2)*L+B.card)<nV) :
    ∃ E ∈ X, ∃ P, E ⊆ P ∧ P.card=C.card ∧ Disjoint P B ∧ PanelFor H k (t+2) S P := by
  let lo := nV/k-z
  let bad (x : V) := onColors C c \ friends H k (t+2) x
  let B' := B ∪ S.biUnion bad
  have hB : B'.card≤B.card+(t+2)*L := by
    have hs := sum_le_sum (s:=S) hLight
    rw [sum_const,smul_eq_mul] at hs
    have hh := hs.trans (Nat.mul_le_mul_right L hS')
    exact (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans hh) _)
  have hTrace' : (∑ x∈S, (missingTrace H C c (t+2) x).card)≤(t+2)*L*nV^t := by
    have hh := sum_le_sum hTrace
    rw [sum_const,smul_eq_mul] at hh
    exact hh.trans ((Nat.mul_le_mul_right _ hS').trans_eq (by ring))
  have hRich (x) (hx : x∈S) (y) (hy : y∉B') (hyC : c y∈C) : rich H k (t+2) {x,y} := by
    have hF : y∈friends H k (t+2) x := by
      by_contra h
      exact hy (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hyC⟩,h⟩⟩))
    exact (friend_mem.mp hF).2
  let cost := shortfall H c (t+2)*nV^(k-(t+2)) +
    (∑ x∈S,(missingTrace H C c (t+2) x).card)*nV^(k-(t+2-1))+B'.card*nV^(k-1)
  have hCostUp : cost ≤ (3*z+2*(t+2)*L+B.card)*nV^(k-1) := by
    have hSF := Nat.mul_le_mul_right (nV^(k-(t+2))) p.shortfall_bound
    have hTL := Nat.mul_le_mul_right (nV^(k-(t+2-1))) hTrace'
    rw [mul_assoc (3*z),← pow_add,show t+1+(k-(t+2))=k-1 by omega] at hSF
    rw [mul_assoc ((t+2)*L),← pow_add,show t+(k-(t+2-1))=k-1 by omega] at hTL
    have hBD := Nat.mul_le_mul_right (nV^(k-1)) hB
    change _*_+_*_+_*_≤_
    nlinarith only [hSF,hTL,hBD]
  have hp : 0<nV := (Nat.mul_pos (show 0<8*k by omega) p.z_pos).trans_le p.large
  have hScale' := Nat.mul_lt_mul_of_pos_right hScale (pow_pos hp (k-1))
  rw [← pow_succ',show k-1+1=k by omega] at hScale'
  have h₁ : deckScale k*cost<nV^k :=
    (Nat.mul_le_mul_left (deckScale k) hCostUp).trans_lt (by
      simpa only [Nat.mul_assoc] using hScale')
  have hLo := (padded_widths (V:=V) p.z_pos (by omega : 3≤k) p.large).1
  have hN := (Nat.pow_le_pow_left hLo k).trans_eq (mul_pow _ _ _)
  have hQ := Nat.mul_le_mul_right (lo^(k-j)) (show lo^j≤4*X.card from hBig)
  rw [← pow_add,Nat.add_sub_of_le hj] at hQ
  have hChoose : k.choose j≤k^k := (num_pow _ _).trans (Nat.pow_le_pow_right (by omega) hj)
  have hCost : k.choose j*cost<X.card*lo^(k-j) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4*(2*k)^k)
    calc
      _ ≤ deckScale k*cost := by
        unfold deckScale
        calc
          _ ≤ (4*(2*k)^k)*(k^k*cost) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hChoose)
          _ = _ := by ring
      _ < nV^k := h₁
      _ ≤ (2*k)^k*lo^k := hN
      _ ≤ _ := (Nat.mul_le_mul_left ((2*k)^k) hQ).trans_eq (by ring)
  obtain ⟨E,hE,P,hEP,hPC,hPB,hP⟩ := choose_panel_over (by omega : 3≤t+2) hk hj C
    (hS.trans subset_union_left) hX p.width_low hRich hCost
  exact ⟨E,hE,P,hEP,hPC,hPB.mono_right subset_union_left,hP⟩

theorem prepared_panel (p : PreparedLinear H c t z) (ht : 1≤t) (hk : t+2≤k)
    (C : Finset (Fin k)) (hS : S⊆B) (hS' : S.card≤t+2)
    (hTrace : ∀ x∈S, (missingTrace H C c (t+2) x).card≤L*nV^t)
    (hLight : ∀ x∈S, (onColors C c \ friends H k (t+2) x).card≤L)
    (hScale : deckScale k*(3*z+2*(t+2)*L+B.card)<nV) :
    ∃ P, P.card=C.card ∧ Disjoint P B ∧ PanelFor H k (t+2) S P := by
  obtain ⟨_,_,P,_,hP,hD,hR⟩ := prepared_panel_over (X:={∅}) p ht hk (j:=0) (by omega) C
    hS hS' (by
      intro T hT
      rw [mem_singleton.mp hT]
      exact mt.mpr ⟨empty_subset _,card_empty,(by simp : Set.InjOn c (↑(∅ : Finset V) : Set V))⟩)
    (by simp) hTrace hLight hScale
  exact ⟨P,hP,hD,hR⟩

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H : Graph V} {x y : V}
variable {k t hi : ℕ} {c : V → Fin k} {i : Fin k}
local notation "nV" => Fintype.card V

def trace (c : V → Fin k) (C : Finset (Fin k)) (r : ℕ) := tr (onColors C c) c r

theorem trace_mono {C C' : Finset (Fin k)} (h : C⊆C') (r : ℕ) :
    trace c C r ⊆ trace c C' r := by
  intro E he
  obtain ⟨hs,hc,hi⟩ := mt.mp he
  exact mt.mpr ⟨fun v hv => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp (hs hv)).2⟩,hc,hi⟩

theorem trace_upper {C : Finset (Fin k)} {r : ℕ}
    (hw : ∀ i∈C, width c i≤hi) :
    (trace c C r).card ≤ C.card.choose r*hi^r := by
  have hSub : (onColors C c).image c ⊆ C := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hv).2
  rw [trace,count _ _ _ hSub]
  exact elem_high (fun i hs => by rw [width_in_colors hs]; exact hw i hs) r

theorem color_link_eq (x : V) :
    family (tr univ c (t+2)) x = trace c (univ.erase (c x)) (t+1) := by
  ext E
  constructor
  · intro h
    obtain ⟨hx,hE⟩ := mem_family.mp h
    obtain ⟨_,hc,hi⟩ := mt.mp hE
    rw [card_insert_of_notMem hx] at hc
    refine mt.mpr ⟨?_,by omega,hi.mono (subset_insert _ _)⟩
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    exact fun he => hx ((hi (mem_insert_of_mem hy) (mem_insert_self _ _) he) ▸ hy)
  · intro he
    have hs (z : V) (hz : z∈onColors (univ.erase (c x)) c) : c z≠c x :=
      (mem_erase.mp (mem_filter.mp hz).2).1
    have h₁ : x∉E := fun h => hs x ((mt.mp he).1 h) rfl
    have h₂ : c x ∉ (onColors (univ.erase (c x)) c).image c := fun h => by
      obtain ⟨z,hz,he⟩ := mem_image.mp h
      exact hs z hz he
    exact mem_family.mpr ⟨h₁,addone he (mem_univ _) (subset_univ _) h₂⟩

theorem degrees_by_trace :
    deg H {x}+(missingTrace H (Balance.sides (c x) i) c (t+2) x).card ≤
      (trace c (Balance.sides (c x) i) (t+1)).card +
      (collisions H c x i).card + deg (H \ tr univ c (t+2)) {x} := by
  let T := trace c (Balance.sides (c x) i) (t+1)
  let L := family H x
  let G := family (H \ tr univ c (t+2)) x
  let C := family (collisions H c x i) x
  have hsub : L⊆(L∩T) ∪ C ∪ G := by
    intro E he
    obtain ⟨hx,hh⟩ := mem_family.mp he
    by_cases hTrans : insert x E∈tr univ c (t+2)
    · by_cases hI : i∈E.image c
      · exact mem_union_left _ (mem_union_right _ (mem_family.mpr ⟨hx,mem_filter.mpr
          ⟨hh,mem_insert_self _ _,by rwa [erase_insert hx]⟩⟩))
      apply mem_union_left _
      apply mem_union_left _
      apply mem_inter.mpr
      refine ⟨he,mt.mpr ⟨?_,?_⟩⟩
      · intro v hv
        have ht : E∈trace c (univ.erase (c x)) (t+1) := by
          rw [← color_link_eq]
          exact mem_family.mpr ⟨hx,hTrans⟩
        exact mem_filter.mpr ⟨mem_univ _,Balance.side_mem.mpr
          ⟨(mem_erase.mp (mem_filter.mp ((mt.mp ht).1 hv)).2).1,
            fun e => hI (e ▸ mem_image_of_mem c hv)⟩⟩
      · have h₁ : E∈family (tr univ c (t+2)) x := mem_family.mpr ⟨hx,hTrans⟩
        rw [color_link_eq] at h₁
        exact (mt.mp h₁).2
    exact mem_union_right _ (mem_family.mpr ⟨hx,mem_sdiff.mpr ⟨hh,hTrans⟩⟩)
  have h₁ := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have h₂ := card_sdiff_add_card_inter T L
  rw [inter_comm T L] at h₂
  change (missingTrace H (Balance.sides (c x) i) c (t+2) x).card+(L∩T).card=T.card at h₂
  have h₃ : C.card≤(collisions H c x i).card := by
    rw [family_card]
    exact card_filter_le _ _
  change (L.card)≤(L∩T).card+C.card+G.card at h₁
  have hL : L.card=deg H {x} := family_card H x
  have hG : G.card=deg (H \ tr univ c (t+2)) {x}  := family_card _ x
  change deg H {x}+(missingTrace H (Balance.sides (c x) i) c (t+2) x).card ≤ T.card+(collisions H c x i).card+deg (H \ tr univ c (t+2)) {x}
  omega

theorem split_trace_sets (hF : H ⊆ trace c (univ.erase (c x)) (t+1)) :
    H \ trace c (Balance.sides (c x) i) (t+1) ⊆
      front (part univ c i) (trace c (Balance.sides (c x) i) t) := by
  intro E he
  obtain ⟨hH,hT⟩ := mem_sdiff.mp he
  obtain ⟨hS,hc,hi⟩ := mt.mp (hF hH)
  have hz : ∃ v∈E, c v=i := by
    by_contra! no
    exact hT (mt.mpr ⟨fun v hv => mem_filter.mpr ⟨mem_univ _,Balance.side_mem.mpr
      ⟨(mem_erase.mp (mem_filter.mp (hS hv)).2).1,no v hv⟩⟩,hc,hi⟩)
  obtain ⟨v,hv,hv'⟩ := hz
  refine front_mem.mpr ⟨v,part_mem.mpr ⟨mem_univ _,hv'⟩,E.erase v,mt.mpr ⟨?_,?_,hi.mono (erase_subset _ _)⟩,
    (insert_erase hv).symm⟩
  · intro w hw
    obtain ⟨hn,hw'⟩ := mem_erase.mp hw
    exact mem_filter.mpr ⟨mem_univ _,Balance.side_mem.mpr
      ⟨(mem_erase.mp (mem_filter.mp (hS hw')).2).1,fun h => hn (hi hw' hv (h.trans hv'.symm))⟩⟩
  rw [card_erase_of_mem hv,hc,Nat.add_sub_cancel]

theorem full_trace_pair_count (hu : Uniform H (t+2)) (ht : 1≤t) (hxy : c x=c y)
    (hne : i≠c x) (hw : ∀ i, width c i≤hi) :
    deg H {x}+deg H {y}+
      (missingTrace H (Balance.sides (c x) i) c (t+2) x).card+
      (missingTrace H (Balance.sides (c x) i) c (t+2) y).card ≤
      (2*(k-2).choose (t+1)+rate k t)*hi^(t+1) +
      ((part (friends H k (t+2) x ∩ friends H k (t+2) y) c i).card +
        2*reserve k (t+2))*nV^t +
      deg (H \ tr univ c (t+2)) {x}+deg (H \ tr univ c (t+2)) {y} := by
  let C := Balance.sides (c x) i
  let K := trace c C (t+1)
  let L (x : V) := family H x
  let G (x : V) := L x ∩ family (tr univ c (t+2)) x
  let U (x : V) := G x \ K
  let Extra (x : V) := family (H \ tr univ c (t+2)) x
  have hL (x : V) : (L x).card ≤ (G x).card+(Extra x).card := by
    have hs : L x ⊆ G x ∪ Extra x := by
      intro E he
      obtain ⟨hx,hE⟩ := mem_family.mp he
      by_cases h : insert x E∈tr univ c (t+2)
      · exact mem_union_left _ (mem_inter.mpr ⟨he,mem_family.mpr ⟨hx,h⟩⟩)
      exact mem_union_right _ (mem_family.mpr ⟨hx,mem_sdiff.mpr ⟨hE,h⟩⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  have hTr (u : V) (hh : c u=c x) : K⊆family (tr univ c (t+2)) u := by
    rw [color_link_eq,hh]
    exact trace_mono (fun _ hi => mem_erase.mpr ⟨(Balance.side_mem.mp hi).1,mem_univ _⟩) _
  have hG (u : V) (hh : c u=c x) :
      (G u).card+(missingTrace H C c (t+2) u).card=K.card+(U u).card := by
    have hEq : K ∩ G u = K ∩ L u := by
      ext E
      simp only [G,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hTr _ hh h.1⟩⟩
    have h₁ := card_sdiff_add_card_inter (G u) K
    have h₂ := card_sdiff_add_card_inter K (L u)
    change (U u).card+((G u)∩K).card=(G u).card at h₁
    rw [inter_comm (G u) K,hEq] at h₁
    change (missingTrace H C c (t+2) u).card+(K∩L u).card=K.card at h₂
    omega
  let F := front (part univ c i) (trace c C t)
  have hSub (u : V) (hh : c u=c x) : U u⊆ F := by
    apply split_trace_sets (x:=x)
    intro E he
    rw [← hh,← color_link_eq]
    exact (mem_inter.mp he).2
  have hCardC : C.card=k-2 := Balance.side_size hne.symm
  have hBoundF : F.card≤rate k t*hi^(t+1) := by
    have hF := front_count (A:=part univ c i) (F:=trace c C t) (fun E hE => disjoint_left.mpr fun v h₁ h₂ =>
      (Balance.side_mem.mp ((mem_filter.mp ((mt.mp hE).1 h₂)).2)).2 (part_mem.mp h₁).2)
    have hTrace := trace_upper (C:=C) (r:=t) (fun i _ => hw i)
    rw [hCardC] at hTrace
    change (front (part univ c i) (trace c C t)).card≤_
    rw [hF,pow_succ]
    unfold rate
    calc
      _ ≤ hi*((k-2).choose t*hi^t) := Nat.mul_le_mul (hw i) hTrace
      _ = _ := by ring
  let B := part (friends H k (t+2) x ∩ friends H k (t+2) y) c i
  let Bad (u : V) := family (weakStar H k (t+2) u) u
  let D := (L x).filter (fun E => ¬Disjoint E B)
  have hInter : U x ∩ U y ⊆ D ∪ Bad x ∪ Bad y := by
    intro E he
    have he₁ := (mem_inter.mp (mem_sdiff.mp (mem_inter.mp he).1).1).1
    have he₂ := (mem_inter.mp (mem_sdiff.mp (mem_inter.mp he).2).1).1
    obtain ⟨v,hV,S,_,rfl⟩ := front_mem.mp (hSub x rfl (mem_inter.mp he).1)
    have hei := (part_mem.mp hV).2
    have hvx : v≠x := fun h => (mem_family.mp he₁).1 (h ▸ mem_insert_self _ _)
    have hvy : v≠y := fun h => (mem_family.mp he₂).1 (h ▸ mem_insert_self _ _)
    by_cases h₁ : rich H k (t+2) {x,v}
    · by_cases h₂ : rich H k (t+2) {y,v}
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he₁,not_disjoint_iff.mpr
          ⟨v,mem_insert_self _ _,part_mem.mpr ⟨mem_inter.mpr ⟨friend_mem.mpr ⟨hvx,h₁⟩,friend_mem.mpr ⟨hvy,h₂⟩⟩,hei⟩⟩⟩))
      exact mem_union_right _ (mem_family.mpr ⟨(mem_family.mp he₂).1,weak_mem.mpr
        ⟨(mem_family.mp he₂).2,mem_insert_self _ _,v,mem_insert_of_mem (mem_insert_self _ _),hvy,h₂⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_family.mpr ⟨(mem_family.mp he₁).1,weak_mem.mpr
      ⟨(mem_family.mp he₁).2,mem_insert_self _ _,v,mem_insert_of_mem (mem_insert_self _ _),hvx,h₁⟩⟩))
  have hCover := cover_count (link_uniform (s:=t+1) hu x) (by omega : 1≤t+1) B
  have hBd (u : V) : (Bad u).card ≤ reserve k (t+2)*nV^t := by
    change (family (weakStar H k (t+2) u) u).card≤_
    rw [family_card]
    exact (card_filter_le _ _).trans (by
      simpa only [Nat.add_sub_cancel] using weak_bound H u k (by omega : 3≤t+2))
  have h₁ := card_union_add_card_inter (U x) (U y)
  have h₂ := card_le_card (union_subset (hSub x rfl) (hSub y hxy.symm))
  have h₃ := (card_le_card hInter).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have h₄ := hG x rfl
  have h₅ := hG y hxy.symm
  have h₆ := hL x
  have h₇ := hL y
  have hK := trace_upper (C:=C) (r:=t+1) (fun i _ => hw i)
  rw [hCardC] at hK
  have hBadX := hBd x
  have hBadY := hBd y
  change D.card ≤ B.card*nV^t at hCover
  dsimp only [L,Extra] at h₆ h₇
  rw [family_card,family_card] at h₆ h₇
  change deg H {x}+deg H {y}+(missingTrace H C c (t+2) x).card+(missingTrace H C c (t+2) y).card≤_
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hK,hCover,hBadX,hBadY,hBoundF]

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H : Graph V} {x : V}
variable {k t z D : ℕ} {c : V → Fin k} {C C' : Finset (Fin k)}
local notation "nV" => Fintype.card V

def eligibilityFactor (k t : ℕ) := 2*k*(2*k)^t+1

structure TraceEligible (H : Graph V) (c : V → Fin k) (t : ℕ) (x : V) (C : Finset (Fin k)) (L : ℕ) : Prop where
  traces : (missingTrace H C c (t+2) x).card≤L*nV^t
  light : (onColors C c \ friends H k (t+2) x).card≤L

theorem TraceEligible.mono {L L' : ℕ} (h : TraceEligible H c t x C L) (hC : C'⊆C) (hL : L≤L') :
    TraceEligible H c t x C' L' := by
  refine ⟨?_,?_⟩
  · have hsub : missingTrace H C' c (t+2) x ⊆ missingTrace H C c (t+2) x := by
      intro T hT
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hT
      exact mem_sdiff.mpr ⟨trace_mono hC _ h1,h2⟩
    exact (card_le_card hsub).trans (h.traces.trans (Nat.mul_le_mul_right _ hL))
  have hsub : onColors C' c \ friends H k (t+2) x ⊆ onColors C c \ friends H k (t+2) x := by
    intro T hT
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hT
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hC (mem_filter.mp h1).2⟩,h2⟩
  exact (card_le_card hsub).trans (h.light.trans hL)

theorem PreparedLinear.trace_eligible (p : PreparedLinear H c t z) (ht : 1≤t) (hk : t+2≤k)
    (hc : c x∉C) (hC : t+1≤C.card)
    (hTrace : (missingTrace H C c (t+2) x).card≤D*nV^t)
    (hN : 2*(2*k)^t*reserve k (t+2)≤nV) :
    TraceEligible H c t x C (eligibilityFactor k t*D) := by
  let lo := nV/k-z
  let A (i : Fin k) := part univ c i \ friends H k (t+2) x
  have hPad := (padded_widths (V:=V) p.z_pos (by omega : 3≤k) p.large).1
  have hLo := (Nat.pow_le_pow_left hPad t).trans_eq (mul_pow _ _ _)
  have hPos : 0<lo := by
    have hh := p.positive hk
    by_contra! h
    change nV≤2*k*lo at hPad
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hPad
    omega
  have hp₁ : 0 < (2*k)^t := pow_pos (by omega) _
  have hWeak : 2*(reserve k (t+2)*nV^(t-1))≤lo^t := by
    have hMul := Nat.mul_le_mul_right (nV^(t-1)) hN
    rw [← pow_succ',show t-1+1=t by omega] at hMul
    have hh := hMul.trans hLo
    apply Nat.le_of_mul_le_mul_left _ hp₁
    exact (Nat.le_of_eq (by ring)).trans hh
  have hA (i : Fin k) (hi : i∈C) : (A i).card ≤ 2*(2*k)^t*D := by
    have h₀ := light_part_count (H:=H) ht hi hC hc (fun i _ => p.width_low i) hWeak
    have h₁ := Nat.mul_le_mul_left 2 hTrace
    have h₂ := Nat.mul_le_mul_left (2*D) hLo
    rw [mul_assoc] at h₂
    have h₃ := h₀.trans (h₁.trans h₂)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hPos t)
    exact h₃.trans_eq (by ring)
  have hSub : onColors C c \ friends H k (t+2) x ⊆ C.biUnion A := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact mem_biUnion.mpr ⟨c y,(mem_filter.mp hy).2,mem_sdiff.mpr ⟨part_mem.mpr ⟨mem_univ _,rfl⟩,hn⟩⟩
  have hh := ((card_le_card hSub).trans card_biUnion_le).trans (sum_le_sum hA)
  rw [sum_const,smul_eq_mul] at hh
  have hC' : C.card≤k := by simpa using card_le_univ C
  have hBound := hh.trans (Nat.mul_le_mul_right _ hC')
  unfold eligibilityFactor
  exact ⟨hTrace.trans (Nat.mul_le_mul_right _ (by nlinarith)),by nlinarith only [hBound]⟩

theorem PreparedLinear.ordinary_eligible (p : PreparedLinear H c t z)
    (ht : 1≤t) (hk : t+2≤k) (hC : c x∉C)
    (hTrace : deg (tr univ c (t+2) \ H) {x}≤D*nV^t)
    (hN : 2*(2*k)^t*reserve k (t+2)≤nV) :
    TraceEligible H c t x C (eligibilityFactor k t*D) := by
  let C' := (univ : Finset (Fin k)).erase (c x)
  have h₁ : c x∉C' := notMem_erase _ _
  have h₂ : t+1≤C'.card := by simp [C']; omega
  have h₃ := (trace_missing_debit (H:=H) (t:=t) h₁).trans hTrace
  exact (p.trace_eligible ht hk h₁ h₂ h₃ hN).mono
    (fun _ hi => mem_erase.mpr ⟨fun eq => hC (eq ▸ hi),mem_univ _⟩) le_rfl

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2700000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H X : Graph V} {J : Graph W} {x y v : V} {a b : W}
variable {k t z L : ℕ} {c : V → Fin k} {U A P S : Finset V}
local notation "nV" => Fintype.card V

theorem seed_pair {Z : Finset V} {u w : V} (hu : u∈S) (hw : w∈S)
    (h : insert u (insert w Z) ∈ H) (hZS : Disjoint Z S)
    (hd : Disjoint (insert u (insert w Z)) P) :
    PanelSeed H S P {u,w} (insert u (insert w Z)) := by
  refine ⟨h,subset_antisymm ?_ ?_,hd⟩
  · intro a ha
    obtain ⟨ha,hs⟩ := mem_inter.mp ha
    rcases mem_insert.mp ha with rfl|ha
    · simp
    rcases mem_insert.mp ha with rfl|ha
    · simp
    exact (disjoint_left.mp hZS ha hs).elim
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_inter.mpr ⟨mem_insert_self _ _,hu⟩
    rw [mem_singleton.mp ha]
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),hw⟩

theorem seed_pair_inter {u w r s : V} {Y Z : Finset V}
    (hu : u∈S) (hw : w∈S) (hr : r∈S) (hs : s∈S) (hd : Disjoint Y Z) :
    insert u (insert w Y) ∩ insert r (insert s Z) ⊆ S := by
  intro a ha
  obtain ⟨h1,h2⟩ := mem_inter.mp ha
  simp only [mem_insert] at h1 h2
  rcases h1 with rfl|rfl|h1
  · exact hu
  · exact hw
  rcases h2 with rfl|rfl|h2
  · exact hr
  · exact hs
  exact (disjoint_left.mp hd h1 h2).elim

theorem bridge_with_row (p : PreparedLinear H c t z) (hu : Uniform H (t+2))
    (hP : CorePair J k t a b) (hLin : linearCore J) (hb : deg J {b}≤1)
    (ht : 1≤t) (hk : t+2<k) (hxy : x≠y) (hyv : y≠v) (hxv : x≠v)
    {C : Finset (Fin k)} (hC : C.card=k-2) (hX : X ⊆ trace c C t)
    (hX' : (nV/k-z)^t≤4*X.card)
    (hFar : (2*(t+2)+k)*nV^(t-1)<X.card)
    (hE₁ : insert x (insert y U)∈H) (hE₂ : insert y (insert v A)∈H)
    (hSc : Disjoint U ({x,y,v} : Finset V)) (hTc : Disjoint A ({x,y,v} : Finset V))
    (hST : Disjoint U A)
    (hRow : ∀ Z ∈ X, insert x (insert v Z) ∈ H)
    (hEligible : ∀ u ∈ ({x,y,v} : Finset V), TraceEligible H c t u C L)
    (hScale : deckScale k*(3*z+2*(t+2)*L+2*(t+2))<nV) :
    copy J H := by
  let S : Finset V := {x,y,v}
  let E₁ := insert x (insert y U)
  let E₂ := insert y (insert v A)
  let B := E₁ ∪ E₂
  have hS : S⊆B := by
    intro w hw
    simp only [S,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact mem_union_left _ (mem_insert_self _ _)
    · exact mem_union_right _ (mem_insert_self _ _)
    exact mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
  have hScard : S.card≤t+2 := by
    have he := card_insert_le x ({y,v} : Finset V)
    rw [card_pair hyv] at he
    change S.card≤3 at he
    omega
  have hBC : B.card≤2*(t+2) := by
    have h := card_union_le E₁ E₂
    rw [hu _ hE₁,hu _ hE₂] at h
    change B.card≤t+2+(t+2) at h
    omega
  obtain ⟨T,hT,P,hTP,hPc,hPB,hG⟩ := prepared_panel_over p ht hk.le (by omega) C hS hScard hX hX'
    (fun _ h => (hEligible _ h).traces) (fun _ h => (hEligible _ h).light)
    ((Nat.mul_le_mul_left (deckScale k) (by omega : 3*z+2*(t+2)*L+B.card≤3*z+2*(t+2)*L+2*(t+2))).trans_lt hScale)
  obtain ⟨d,hda,hdb,hSep⟩ := third_uncovered (r:=t+2) (by rwa [Nat.add_sub_cancel]) (by omega) hk hb
  have hxy' : x∈S := mem_insert_self _ _
  have hy' : y∈S := mem_insert_of_mem (mem_insert_self _ _)
  have hv' : v∈S := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  refine bridge_copy hu hP.uniform hLin (by omega) hP.card_ground (by omega)
    hP.distinct hdb.symm hda.symm hxy hyv hxv hP.separate hSep hG
    (seed_pair hxy' hy' hE₁ hSc (hPB.symm.mono_left subset_union_left))
    (seed_pair hy' hv' hE₂ hTc (hPB.symm.mono_left subset_union_right))
    (seed_pair_inter hxy' hy' hy' hv' hST) ?_ ?_
  · exact ⟨T,hTP,by rw [Nat.add_sub_cancel]; exact (mt.mp (hX hT)).2.1,hRow T hT⟩
  intro _
  have hK : (B∪P).card≤2*(t+2)+k :=
    (card_union_le _ _).trans (Nat.add_le_add hBC (by omega))
  have hAvoid' := (Nat.mul_le_mul_right (nV^(t-1)) hK).trans_lt hFar
  obtain ⟨Z,hZ,hAway⟩ := many_avoid (fun Z hZ => (mt.mp (hX hZ)).2.1) ht hAvoid'
  have hZB := hAway.mono_right (subset_union_left : B⊆B∪P)
  have hZP := hAway.mono_right (subset_union_right : P⊆B∪P)
  have hD₁ : Disjoint (insert x (insert v Z)) P := by
    apply disjoint_left.mpr
    intro w hw hwP
    simp only [mem_insert] at hw
    rcases hw with rfl|rfl|hw
    · exact disjoint_left.mp hPB hwP (hS hxy')
    · exact disjoint_left.mp hPB hwP (hS hv')
    exact disjoint_left.mp hZP hw hwP
  refine ⟨insert x (insert v Z),seed_pair hxy' hv' (hRow Z hZ) (hZB.mono_right hS) hD₁,?_ ,?_⟩
  · exact seed_pair_inter hxy' hy' hxy' hv' (hZB.symm.mono_left
      ((subset_insert y U).trans ((subset_insert x _).trans subset_union_left)))
  exact seed_pair_inter hy' hv' hxy' hv' (hZB.symm.mono_left
    ((subset_insert v A).trans ((subset_insert y _).trans subset_union_right)))

end GeneralExtension
end


section
open Finset Turan Faces QLayer ManyParts
namespace ManyParts.Grid
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H F : Graph V} {E : Finset V} {x y : V}
variable {p t T m d : ℕ} {q : Grid V (Fin (p+2)) t}

structure LinearSplit (q : Grid V (Fin (p+2)) t) (H : Graph V) : Prop where
  old : outside H q.v ⊆ q.base
  link : q.good (family H q.v)
  split : ∀ E ∈ family H q.v, ∀ x∈E, x∈q.A → ∀ y∈E, y∈q.B → False

theorem LinearSplit.swap (h : q.LinearSplit H) : q.swap.LinearSplit H :=
  ⟨h.old,h.link,fun E he y hy hy' x hx hx' => h.split E he x hx hx' y hy hy'⟩

theorem linear_left_ray (h : q.good (family H q.v)) (he : E ∈ family H q.v)
    (hx : x∈q.A) (hxe : x∈E) (hb : ∀ y∈E, y∉q.B) :
    E.erase x ∈ q.ray H x := by
  refine mem_filter.mpr ⟨?_,by rwa [insert_erase hxe]⟩
  obtain ⟨hs,hc,hi⟩ := mt.mp (h he)
  refine mt.mpr ⟨?_,by rw [card_erase_of_mem hxe,hc,Nat.add_sub_cancel],hi.mono (erase_subset _ _)⟩
  intro z hz
  obtain ⟨hn,hz⟩ := mem_erase.mp hz
  refine q.rest.mpr ⟨hs hz,fun eq => hn (hi hz hxe (eq.trans (q.left.mp hx).2.symm)),?_⟩
  exact fun eq => hb z hz (q.right.mpr ⟨hs hz,eq⟩)

theorem LinearSplit.link_bound (h : q.LinearSplit H) :
    (family H q.v).card ≤ (q.P (t+1)).card+q.raySum H+q.swap.raySum H := by
  let X := q.A.biUnion fun x => (q.ray H x).image (insert x)
  let Y := q.swap.A.biUnion fun x => (q.swap.ray H x).image (insert x)
  have hs : family H q.v ⊆ q.P (t+1) ∪ X ∪ Y := by
    intro E he
    by_cases ha : ∃ x ∈ E, x ∈ q.A
    · obtain ⟨x,hx,ha⟩ := ha
      have hr := linear_left_ray h.link he ha hx (h.split E he x hx ha)
      exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨x,ha,mem_image.mpr ⟨_,hr,insert_erase hx⟩⟩))
    push Not at ha
    by_cases hb : ∃ y ∈ E, y ∈ q.B
    · obtain ⟨y,hy,hb⟩ := hb
      have hr := linear_left_ray h.swap.link he hb hy ha
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,hb,mem_image.mpr ⟨_,hr,insert_erase hy⟩⟩)
    push Not at hb
    obtain ⟨hu,he'⟩ := mt.mp (h.link he)
    refine mem_union_left _ (mem_union_left _ (mt.mpr ⟨?_,he'⟩))
    intro x hx
    exact q.rest.mpr ⟨hu hx,fun eq => ha x hx (q.left.mpr ⟨hu hx,eq⟩),
      fun eq => hb x hx (q.right.mpr ⟨hu hx,eq⟩)⟩
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (q.from_rays H) _))
      (q.swap.from_rays H)))

theorem LinearSplit.exact_upper (h : q.LinearSplit H) (hr : q.Room m) (hb : q.Budget 1 d)
    (hRows : q.LinearRows H T) (hT : t*(Fintype.card V)^(t-1)≤T) :
    H.card≤q.base.card+(q.P (t+1)).card+d := by
  have h₁ := hRows.bound hr hb hT
  have h₂ := h.link_bound
  have h₃ := q.debt_total H
  have h₄ := split_degree H q.v
  rw [card_sdiff_of_subset h.old] at h₃
  have h₅ := card_le_card h.old
  rw [← family_card] at h₄
  omega

def sideTrace (q : Grid V (Fin (p+2)) t) := tr (q.old.filter (fun x => q.c x≠q.l)) q.c (t+1)

theorem side_trace_split (hF : F ⊆ q.sideTrace) :
    F.card ≤ (q.P (t+1)).card + ∑ y ∈ q.B, (q.row (front {q.v} F) q.v y).card := by
  let X (y : V) := (q.row (front {q.v} F) q.v y).image (insert y)
  have hsub : F ⊆ q.P (t+1) ∪ q.B.biUnion X := by
    intro E he
    obtain ⟨hs,hc,hi⟩ := mt.mp (hF he)
    by_cases h : ∃ y∈E, y∈q.B
    · obtain ⟨y,hy,hy'⟩ := h
      have hrow : E.erase y∈q.row (front {q.v} F) q.v y := by
        refine mem_filter.mpr ⟨mt.mpr ⟨?_,by rw [card_erase_of_mem hy,hc,Nat.add_sub_cancel],hi.mono (erase_subset _ _)⟩,?_⟩
        · intro x hx
          obtain ⟨hn,hx⟩ := mem_erase.mp hx
          have hxs := mem_filter.mp (hs hx)
          exact q.rest.mpr ⟨hxs.1,hxs.2,fun he => hn (hi hx hy (he.trans (q.right.mp hy').2.symm))⟩
        rw [insert_erase hy]
        exact front_mem.mpr ⟨q.v,mem_singleton_self _,E,he,rfl⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy',mem_image.mpr ⟨_,hrow,insert_erase hy⟩⟩)
    push Not at h
    exact mem_union_left _ (mt.mpr ⟨fun x hx => q.rest.mpr
      ⟨(mem_filter.mp (hs hx)).1,(mem_filter.mp (hs hx)).2,
        fun he => h x hx (q.right.mpr ⟨(mem_filter.mp (hs hx)).1,he⟩)⟩,hc,hi⟩)
  apply (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  exact sum_le_sum (fun _ _ => card_image_le)

theorem row_of_front {v : V} (hn : v∉q.R) (hvy : v≠y)
    (hV : ∀ E∈F, v∉E) :
    q.row (front {v} F) v y = (q.P t).filter (fun E => insert y E ∈ F) := by
  ext E
  simp only [row,mem_filter]
  refine and_congr_right (fun hE => ⟨?_,?_⟩)
  · intro h
    obtain ⟨u,hu,W,hW,he⟩ := front_mem.mp h
    rw [mem_singleton.mp hu] at he
    have hh := congrArg (fun E : Finset V => E.erase v) he
    change (insert v (insert y E)).erase v=(insert v W).erase v at hh
    rw [erase_insert (by
      intro h
      rcases mem_insert.mp h with h|h
      · exact hvy h
      exact hn ((mt.mp hE).1 h)),erase_insert (hV W hW)] at hh
    rwa [hh]
  · exact fun h => front_mem.mpr ⟨v,mem_singleton_self _,_,h,rfl⟩

end ManyParts.Grid
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4600000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {x y v : V} {a b : W}
variable {k t z G U M : ℕ} {c : V → Fin k} {i : Fin k}
local notation "nV" => Fintype.card V

def soloFee (k t : ℕ) := widthError k t + 6
def pairTraceFee (k t : ℕ) := 2*widthError k t + 9
def fullTraceFee (k t : ℕ) := vertexFee k t+conflictFee k t+1
def layoutFee (k t : ℕ) :=
  eligibilityFactor k t * (soloFee k t + vertexFee k t + fullTraceFee k t + pairTraceFee k t + 1)

structure LinearHub (H : Graph V) (c : V → Fin k) (t : ℕ) (v : V) (i : Fin k) (L : ℕ) : Prop where
  distinct : i≠c v
  conflicts : ∀ E∈H, ∀ x∈E, ∀ y∈E, x≠y → c x=c y → x=v ∨ y=v
  hub : TraceEligible H c t v (Balance.sides (c v) i) L
  normal : ∀ x≠v, TraceEligible H c t x (univ.erase (c x)) L

structure LinearPair (H : Graph V) (c : V → Fin k) (t : ℕ) (x y : V) (i : Fin k) (L : ℕ) : Prop where
  distinct : i≠c x
  pair_ne : x≠y
  same : c x=c y
  seen : ∃ E∈H, x∈E ∧ y∈E
  conflicts : ∀ E∈H, ∀ u∈E, ∀ v∈E, u≠v → c u=c v → ({u,v} : Finset V)={x,y}
  left : TraceEligible H c t x (Balance.sides (c x) i) L
  right : TraceEligible H c t y (Balance.sides (c x) i) L
  normal : ∀ v≠x, v≠y → TraceEligible H c t v (univ.erase (c v)) L

theorem PreparedLinear.hub_bounds (p : PreparedLinear H c t z)
    (hu : Uniform H (t+2)) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2<k) (hi : i≠c v)
    (hOrd : ∀ m≥nV-3, ex (t+2) m (forbid J) ≤ turan k (t+2) m)
    (hHigh : turan k (t+2) nV ≤ H.card + lead k t nV + (smallError k t+(t+1))*nV^t)
    (hErr : deletionError k t≤z) (hz : z≤U)
    (hSparse : (part (friends H k (t+2) v) c i).card<U) :
    (missingTrace H (Balance.sides (c v) i) c (t+2) v).card≤soloFee k t*U*nV^t ∧
      ∀ w≠v, topDegree k t nV≤deg H {w}+soloFee k t*U*nV^t := by
  let C := rate k t
  let A := (k-2).choose (t+1)
  let T := (k-1).choose (t+1)
  let cost := (missingTrace H (Balance.sides (c v) i) c (t+2) v).card
  have hW := degrees_by_trace (H:=H) (x:=v) (i:=i) (c:=c) (t:=t)
  have hC := Balance.side_size hi.symm
  have hh := trace_upper (C:=Balance.sides (c v) i) (r:=t+1) (fun i _ => p.width_high i)
  rw [hC] at hh
  have hSide : A*(nV/k+1+z)^(t+1) ≤ A*(nV/k)^(t+1)+widthError k t*z*nV^t := by
    have hp := p.positive hk.le
    have hf := (padded_widths (V:=V) p.z_pos (by omega : 3≤k) p.large).2
    have he := pow_orbit hp hf (Nat.div_le_self nV k)
      (show nV/k+1+z≤nV/k+2*z by have := p.z_pos; omega) t
    have h := Nat.mul_le_mul_left A he
    have hAT : A≤T := by
      have := rate_eq_sub hk.le
      change T=C+A at this
      omega
    have hR := Nat.mul_le_mul_right (2*(t+1)*z*nV^t) hAT
    unfold widthError
    nlinarith only [h,hR]
  have hCol := coll_bound hu (by omega : 3≤t+2) c v i
  rw [Nat.add_sub_cancel] at hCol
  have hR := p.reserve_le
  have hCol' : (collisions H c v i).card≤2*U*nV^t :=
    hCol.trans (Nat.mul_le_mul_right _ (by omega))
  have hCeil : deg H {v}+cost≤A*(nV/k)^(t+1)+(soloFee k t-1)*U*nV^t := by
    have hPrice := Nat.mul_le_mul_right (nV^t) (Nat.mul_le_mul_left (widthError k t+5) hz)
    unfold soloFee
    rw [show widthError k t+6-1=widthError k t+5 by omega]
    change deg H {v}+cost≤_ at hW
    nlinarith only [hW,hh,hSide,hCol',p.added_small v,hPrice]
  have hEq : T=C+A := rate_eq_sub hk.le
  have hLow := near_top_sum hu hf ht hk.le hOrd hHigh (U:={v}) (by simp)
  rw [card_singleton,one_mul,sum_singleton] at hLow
  change T*(nV/k)^(t+1)≤deg H {v}+C*(nV/k)^(t+1)+deletionError k t*nV^t at hLow
  have hErr' := Nat.mul_le_mul_right (nV^t) (hErr.trans hz)
  have hE : soloFee k t-1+1=soloFee k t := by unfold soloFee; omega
  refine ⟨?_ ,?_⟩
  · change cost≤soloFee k t*U*nV^t
    rw [← hE]
    nlinarith only [hLow,hCeil,hErr',Nat.mul_le_mul_right ((nV/k)^(t+1)) hEq.ge]
  intro w hw
  have hSum := near_top_sum hu hf ht hk.le hOrd hHigh (U:={w,v}) (by rw [card_pair hw]; decide)
  rw [card_pair hw,sum_pair hw] at hSum
  change 2*(T*(nV/k)^(t+1))≤deg H {w}+deg H {v}+C*(nV/k)^(t+1)+deletionError k t*nV^t at hSum
  unfold topDegree
  rw [← hE]
  nlinarith only [hSum,hCeil,hErr',Nat.zero_le cost,Nat.mul_le_mul_right ((nV/k)^(t+1)) hEq.ge]

theorem PreparedLinear.pair_trace_bounds (p : PreparedLinear H c t z)
    (hu : Uniform H (t+2)) (hf : ¬copy J H)
    (ht : 1≤t) (hk : t+2<k) (hn : x≠y) (hxy : c x=c y) (hi : i≠c x)
    (hOrd : ∀ m≥nV-3, ex (t+2) m (forbid J) ≤ turan k (t+2) m)
    (hHigh : turan k (t+2) nV ≤ H.card + lead k t nV + (smallError k t+(t+1))*nV^t)
    (hErr : deletionError k t≤z) (hG : (part (friends H k (t+2) x ∩ friends H k (t+2) y) c i).card≤G) :
    (missingTrace H (Balance.sides (c x) i) c (t+2) x).card+
      (missingTrace H (Balance.sides (c x) i) c (t+2) y).card≤(pairTraceFee k t*z+G)*nV^t := by
  let C := rate k t
  let A := (k-2).choose (t+1)
  let T := (k-1).choose (t+1)
  have hW := full_trace_pair_count hu ht hxy hi p.width_high
  have hE : T=C+A := rate_eq_sub hk.le
  have h₁ : (2*A+C)*(nV/k+1+z)^(t+1)≤
      (2*A+C)*(nV/k)^(t+1) + 2*widthError k t*z*nV^t := by
    have hp := p.positive hk.le
    have hf := (padded_widths (V:=V) p.z_pos (by omega : 3≤k) p.large).2
    have he := pow_orbit hp hf (Nat.div_le_self nV k)
      (show nV/k+1+z≤nV/k+2*z by have := p.z_pos; omega) t
    have hh := Nat.mul_le_mul_left (2*A+C) he
    have hh' := Nat.mul_le_mul_right (2*(t+1)*z*nV^t) (show 2*A+C≤2*T by omega)
    unfold widthError
    nlinarith only [hh,hh']
  have h₂ := near_top_sum hu hf ht hk.le hOrd hHigh (U:={x,y}) (by rw [card_pair hn]; decide)
  rw [card_pair hn,sum_pair hn] at h₂
  change 2*(T*(nV/k)^(t+1)) ≤ deg H {x}+deg H {y}+C*(nV/k)^(t+1)+deletionError k t*nV^t at h₂
  have h₃ := Nat.mul_le_mul_right (nV^t) (show
    (part (friends H k (t+2) x ∩ friends H k (t+2) y) c i).card+2*reserve k (t+2)≤G+2*z from
      Nat.add_le_add hG (Nat.mul_le_mul_left _ p.reserve_le))
  have h₄ := Nat.mul_le_mul_right (nV^t) hErr
  have h₅ := Nat.mul_le_mul_right ((nV/k)^(t+1)) hE.ge
  unfold pairTraceFee
  nlinarith only [hW,h₁,h₂,h₃,h₄,h₅,p.added_small x,p.added_small y]

theorem linear_layout (p : PreparedLinear H c t z)
    (hu : Uniform H (t+2)) (hP : CorePair J k t a b) (hf : ¬copy J H) (hNon : ¬Strong k H)
    (ht : 1≤t) (hk : t+2<k) (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (hOrd : ∀ m≥nV-3, ex (t+2) m (forbid J) ≤ turan k (t+2) m)
    (hHigh : turan k (t+2) nV ≤ H.card + lead k t nV + (smallError k t+(t+1))*nV^t)
    (hErr : deletionError k t≤z) (hzu : z≤U) (hgu : G+eligibilityFactor k t*fullTraceFee k t*z≤U)
    (hmg : nV≤M*G) (hglo : G≤nV/k-z)
    (hN : 2*(2*k)^t*reserve k (t+2)≤nV)
    (hFirst : (2*k)^(t+1)*(2*(soloFee k t*U)+conflictFee k t*z)<nV)
    (hSecond : (2*k)^(t+1)*(M^k*(2*vertexFee k t+1+2+
        4*((k-1).choose (t+1)*(2*k)^k)+rate k t*(t+1)))*z<nV) :
    (∃ v i, LinearHub H c t v i (layoutFee k t*U)) ∨
      ∃ x y i, LinearPair H c t x y i (layoutFee k t*U) := by
  have hGE : G≤U := by omega
  by_cases hHub : ∃ v i, i≠c v ∧ (part (friends H k (t+2) v) c i).card<U
  · obtain ⟨v,i,hi,hsp⟩ := hHub
    have hG := p.hub_bounds hu hf ht hk hi hOrd hHigh hErr hzu hsp
    refine Or.inl ⟨v,i,⟨hi,?_,?_,?_⟩⟩
    · intro E he x hx y hy hn hxy
      by_contra! hn'
      exact p.conflict_not_both_high hu hP hf ht hk.le he hx hy hn hxy
        (hG.2 x hn'.1) (hG.2 y hn'.2) hFirst
    · refine (p.trace_eligible ht hk.le (C:=Balance.sides (c v) i) (D:=soloFee k t*U)
        (fun hs => (Balance.side_mem.mp hs).1 rfl) ?_ hG.1 hN).mono (Subset.rfl) ?_
      · rw [Balance.side_size hi.symm]
        omega
      · unfold layoutFee
        have := Nat.mul_le_mul_left (eligibilityFactor k t) (show soloFee k t*U≤
          (soloFee k t+vertexFee k t+fullTraceFee k t+pairTraceFee k t+1)*U by gcongr; omega)
        nlinarith only [this]
    · intro x hx
      have hD := p.deficit ht hk.le x (hG.2 x hx)
      have hD' : deg (tr univ c (t+2) \ H) {x}≤((vertexFee k t+soloFee k t)*U)*nV^t :=
        hD.trans (Nat.mul_le_mul_right _ (by
          have hh := Nat.mul_le_mul_left (vertexFee k t) hzu
          nlinarith only [hh]))
      refine (p.ordinary_eligible ht hk.le (notMem_erase _ _) hD' hN).mono (Subset.rfl) ?_
      unfold layoutFee
      have hh := Nat.mul_le_mul_right U (show vertexFee k t+soloFee k t≤
        soloFee k t+vertexFee k t+fullTraceFee k t+pairTraceFee k t+1 by omega)
      nlinarith only [Nat.mul_le_mul_left (eligibilityFactor k t) hh]
  push Not at hHub
  obtain ⟨E,hE,x,hx,y,hy,hxy,hcxy⟩ := same_color hNon c
  have hCommon {u w : V} {F : Finset V} (hF : F∈H) (hu' : u∈F) (hw' : w∈F) (huw : u≠w) (hcol : c u=c w) :=
    p.common_small hu hP hf ht hk hA hB hF hu' hw' huw hcol hOrd hHigh hErr hmg hglo hSecond
  obtain ⟨i,hi,hsp⟩ := hCommon hE hx hy hxy hcxy
  have hNormal (v) (hvx : v≠x) (hvy : v≠y) :
      TraceEligible H c t v (univ.erase (c v)) (eligibilityFactor k t*(fullTraceFee k t*z)) := by
    have h := p.outside_conflict_high hu hP hf ht hk.le hE hx hy hxy hcxy hOrd hHigh hErr hvx hvy
    have hD := p.deficit ht hk.le v h
    apply p.ordinary_eligible ht hk.le (notMem_erase _ _) _ hN
    unfold fullTraceFee
    nlinarith only [hD]
  have hNo (u w : V) (hu' : u≠x) (hu'' : u≠y) {F : Finset V}
      (hF : F∈H) (huF : u∈F) (hwF : w∈F) (huw : u≠w) (hCol : c u=c w) : False := by
    obtain ⟨j,hj,hComm⟩ := hCommon hF huF hwF huw hCol
    have hV := (hNormal u hu' hu'').light
    have hDj : part (friends H k (t+2) w) c j ⊆
        part (friends H k (t+2) u ∩ friends H k (t+2) w) c j ∪
          (onColors (univ.erase (c u)) c \ friends H k (t+2) u) := by
      intro v hv
      obtain ⟨hv,hv'⟩ := part_mem.mp hv
      by_cases h : v∈friends H k (t+2) u
      · exact mem_union_left _ (part_mem.mpr ⟨mem_inter.mpr ⟨h,hv⟩,hv'⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,mem_erase.mpr ⟨fun h => hj (hv'.symm.trans h),mem_univ _⟩⟩,h⟩)
    have hDeg := (card_le_card hDj).trans (card_union_le _ _)
    have hLo := hHub w j (by rwa [← hCol])
    nlinarith only [hDeg,hV,hLo,hComm,hgu]
  have hTr := p.pair_trace_bounds hu hf ht hk hxy hcxy hi hOrd hHigh hErr hsp.le
  have hPalette : t+1≤(Balance.sides (c x) i).card := by rw [Balance.side_size hi.symm]; omega
  have hExc (v) (hv : v=x ∨ v=y) : TraceEligible H c t v (Balance.sides (c x) i) (layoutFee k t*U) := by
    have hv' : c v=c x := by rcases hv with rfl|rfl; rfl; exact hcxy.symm
    have hTrace : (missingTrace H (Balance.sides (c x) i) c (t+2) v).card≤((pairTraceFee k t+1)*U)*nV^t := by
      have hZ := Nat.mul_le_mul_left (pairTraceFee k t) hzu
      have hZ' := Nat.mul_le_mul_right (nV^t) (Nat.add_le_add hZ hGE)
      rcases hv with hv|hv
      · rw [hv]
        nlinarith only [hTr,hZ',Nat.zero_le (missingTrace H (Balance.sides (c x) i) c (t+2) y).card]
      rw [hv]
      nlinarith only [hTr,hZ',Nat.zero_le (missingTrace H (Balance.sides (c x) i) c (t+2) x).card]
    refine (p.trace_eligible ht hk.le (fun h => (Balance.side_mem.mp h).1 hv') hPalette hTrace hN).mono Subset.rfl ?_
    have hh := Nat.mul_le_mul_right U (show pairTraceFee k t+1≤
      soloFee k t+vertexFee k t+fullTraceFee k t+pairTraceFee k t+1 by omega)
    unfold layoutFee
    nlinarith only [Nat.mul_le_mul_left (eligibilityFactor k t) hh]
  refine Or.inr ⟨x,y,i,⟨hi,hxy,hcxy,⟨E,hE,hx,hy⟩,?_,
    hExc x (Or.inl rfl),hExc y (Or.inr rfl),?_⟩⟩
  · intro F hF u hu' w hw' huw hCol
    have hu : u=x ∨ u=y := by by_contra! hn; exact hNo u w hn.1 hn.2 hF hu' hw' huw hCol
    have hw : w=x ∨ w=y := by by_contra! hn; exact hNo w u hn.1 hn.2 hF hw' hu' huw.symm hCol.symm
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> first | contradiction | rfl | exact Finset.pair_comm _ _
  intro v hvx hvy
  have h := Nat.mul_le_mul_left (fullTraceFee k t) hzu
  have hh := Nat.mul_le_mul_right U (show fullTraceFee k t≤
    soloFee k t+vertexFee k t+fullTraceFee k t+pairTraceFee k t+1 by omega)
  refine (hNormal v hvx hvy).mono Subset.rfl ?_
  unfold layoutFee
  nlinarith only [Nat.mul_le_mul_left (eligibilityFactor k t) (h.trans hh)]

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {x y v : V} {a b : W}
variable {p t z L : ℕ} {c : V → Fin (p+2)} {i : Fin (p+2)}
local notation "nV" => Fintype.card V
local notation "k" => (p+2)

def boardStart (K t : ℕ) :=
  16*K+(2*K)^t*(4*(2*(t+2)+K)+1)+(4*K)^t*(2*(2*t)+t*t)

theorem width_remove (c : V → Fin k) (v : V) (i : Fin k) :
    width c i ≤ (part (univ.erase v) c i).card+1 := by
  have hEq : (part univ c i).erase v=part (univ.erase v) c i := by
    ext x
    simp only [part_mem,mem_erase]
    tauto
  by_cases h : v ∈ part univ c i
  · have hc := card_erase_add_one h
    rw [hEq] at hc
    exact hc.ge
  rw [← hEq,erase_eq_of_notMem h]
  exact Nat.le_succ _

theorem board_wide (p₀ : PreparedLinear H c t z) (hk : t<p) (hN : boardStart k t≤nV) (v : V) :
    ∀ i, 2≤(part (univ.erase v) c i).card := by
  have hPad := (padded_widths (V:=V) p₀.z_pos (by omega : 3≤k) p₀.large).1
  have hN' : 16*k≤nV := by unfold boardStart at hN; omega
  have hlo : 8≤nV/k-z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*k by positivity)
    exact (show 2*k*8≤nV by omega).trans hPad
  intro i
  exact le_trans (by omega : 2≤nV/k-z-1) (by
    have h := (p₀.width_low i).trans (width_remove c v i)
    omega)

def linearBoard (p₀ : PreparedLinear H c t z) (ht : 1≤t) (hk : t<p)
    (hN : boardStart k t≤nV) (v : V) (hi : i≠c v) : Grid V (Fin k) t :=
  ⟨v,c,c v,i,hi.symm,board_wide p₀ hk hN v,by rw [Fintype.card_fin]; omega,ht⟩

theorem prepared_board_room (p₀ : PreparedLinear H c t z) (ht : 1≤t) (hk : t<p)
    (hN : boardStart k t≤nV) (v : V) (hi : i≠c v) :
    (linearBoard p₀ ht hk hN v hi).Room (nV/k-z-2) := by
  let m := nV/k-z-2
  have hPad := (padded_widths (V:=V) p₀.z_pos (by omega : 3≤k) p₀.large).1
  have hN' : 16*k≤nV := by unfold boardStart at hN; omega
  have hLo : 8≤nV/k-z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*k by positivity)
    exact (show 2*k*8≤nV by omega).trans hPad
  have hN₁ : nV≤(4*k)*m := by
    have h := Nat.mul_le_mul_left (2*k) (show nV/k-z≤2*m by unfold m; omega)
    exact hPad.trans (h.trans_eq (by ring))
  have hPow := (Nat.pow_le_pow_left hN₁ t).trans_eq (mul_pow _ _ _)
  have hN₂ : (4*k)^t*(2*(2*t)+t*t)≤nV := by unfold boardStart at hN; omega
  have hMul := Nat.mul_le_mul_right (nV^(t-1)) hN₂
  rw [← pow_succ',show t-1+1=t by omega] at hMul
  have hTotal : (2*(2*t)+t*t)*nV^(t-1)≤m^t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(4*k)^t by positivity)
    simpa only [mul_assoc] using hMul.trans hPow
  refine ⟨?_ ,?_ ,?_⟩
  · intro j
    change m+1≤(part (univ.erase v) c j).card
    have := (p₀.width_low j).trans (width_remove c v j)
    unfold m
    omega
  · exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hTotal
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hTotal

theorem board_P_trace (q : Grid V (Fin k) t) (hv : q.c q.v=q.l) (j : ℕ) :
    q.P j=trace q.c (Balance.sides q.l q.r) j := by
  have hR : q.R=onColors (Balance.sides q.l q.r) q.c := by
    ext w
    rw [q.rest,onColors,mem_filter,Balance.side_mem]
    refine ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨q.old_mem.mpr (fun e => h.2.1 (e ▸ hv)),h.2⟩⟩
  rw [Grid.P,hR]
  rfl

theorem board_P_lower (q : Grid V (Fin k) t) (p₀ : PreparedLinear H q.c t z) (hv : q.c q.v=q.l) :
    (nV/k-z)^t≤(q.P t).card := by
  rw [board_P_trace q hv,trace]
  have hSub : (onColors (Balance.sides q.l q.r) q.c).image q.c⊆Balance.sides q.l q.r := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hv).2
  rw [count _ _ _ hSub]
  have hL := elem_low (U:=Balance.sides q.l q.r) (s:=fun i => (part (onColors (Balance.sides q.l q.r) q.c) q.c i).card)
    (m:=nV/k-z) (fun i hi => by dsimp only; rw [width_in_colors hi]; exact p₀.width_low i) t
  rw [Balance.side_size q.diff] at hL
  have hK : 1≤(k-2).choose t := Nat.choose_pos (by have := q.room; rw [Fintype.card_fin] at this; omega)
  exact (Nat.le_mul_of_pos_left _ hK).trans hL

theorem prepared_row_large (p₀ : PreparedLinear H c t z) (ht : 1≤t) (hk : t<p)
    (hN : boardStart k t≤nV) {B : ℕ} (hB : (nV/k-z)^t<4*B) :
    (2*(t+2)+k)*nV^(t-1)<B := by
  have hPad := (padded_widths (V:=V) p₀.z_pos (by omega : 3≤k) p₀.large).1
  have hPow := (Nat.pow_le_pow_left hPad t).trans_eq (mul_pow _ _ _)
  have hN' : (2*k)^t*(4*(2*(t+2)+k)+1)≤nV := by unfold boardStart at hN; omega
  have hh := Nat.mul_le_mul_right (nV^(t-1)) hN'
  rw [← pow_succ',show t-1+1=t by omega] at hh
  have h₀ := hh.trans hPow
  have h₁ : (4*(2*(t+2)+k)+1)*nV^(t-1)≤(nV/k-z)^t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2*k)^t by positivity)
    simpa only [mul_assoc] using h₀
  nlinarith only [h₁,hB,Nat.zero_le (nV^(t-1))]

theorem copy_on_mixed_seed (q : Grid V (Fin k) t) (p₀ : PreparedLinear H q.c t z)
    (hu : Uniform H (t+2)) (hJ : Uniform J (t+2)) (hLin : linearCore J) (hJE : J.Nonempty)
    (hW : Fintype.card W=k+1)
    {E : Finset V} (hE : E∈family H q.v) (hGood : E∈tr q.old q.c (t+1))
    (hl : q.l∈E.image q.c) (hr : q.r∈E.image q.c)
    (hg : ∀ x∈insert q.v E, TraceEligible H q.c t x
      (if x=q.v then Balance.sides q.l q.r else
        if q.c x=q.l then Balance.sides q.l q.r else univ.erase (q.c x)) L)
    (hScale : deckScale k*(3*z+2*(t+2)*L+2*(t+2))<nV) :
    copy J H := by
  let C := univ \ E.image q.c
  let S := insert q.v E
  have hC : C.card=k-(t+1) := by
    unfold C
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_image_of_injOn (mt.mp hGood).2.2,(mt.mp hGood).2.1]
  have hC' : C ⊆ Balance.sides q.l q.r := fun i hi => Balance.side_mem.mpr
    ⟨fun h => (mem_sdiff.mp hi).2 (h.symm ▸ hl),fun h => (mem_sdiff.mp hi).2 (h.symm ▸ hr)⟩
  have hS : S∈H := (mem_family.mp hE).2
  have hSC := hu _ hS
  have hG (x) (hx : x∈S) : TraceEligible H q.c t x C L := by
    have h := hg x hx
    split at h
    · exact h.mono hC' le_rfl
    rename_i he
    split at h
    · exact h.mono hC' le_rfl
    refine h.mono (fun i hi => mem_erase.mpr ⟨?_,mem_univ _⟩) le_rfl
    intro hEq
    apply (mem_sdiff.mp hi).2
    rw [hEq]
    exact mem_image_of_mem _ ((mem_insert.mp hx).resolve_left he)
  have hk : t+2<k := by simpa only [Fintype.card_fin] using q.room
  have hFee : deckScale k*(3*z+2*(t+2)*L+S.card)<nV := by
    rw [hSC]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0<2)) _)).trans_lt hScale
  obtain ⟨P,hPc,_,hPanel⟩ := prepared_panel p₀ q.pos hk.le C Subset.rfl hSC.le
    (fun x hx => (hG x hx).traces) (fun x hx => (hG x hx).light) hFee
  obtain ⟨T,hT⟩ := hJE
  rw [hC] at hPc
  have ht := q.pos
  have hPc' : P.card+(t+2)=k+1 := by omega
  exact pin_core_panel hu hJ hLin (by omega) hW hT hS hPc' hPanel

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer ManyParts.Grid
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H X : Graph V} {J : Graph W} {x y v : V} {a b : W}
variable {p t z L : ℕ} {q : Grid V (Fin (p+2)) t}
local notation "nV" => Fintype.card V
local notation "k" => (p+2)

theorem grid_bridge (p₀ : PreparedLinear H q.c t z) (hu : Uniform H (t+2))
    (hP : CorePair J k t a b) (hLin : linearCore J) (hb : deg J {b}≤1)
    (hv : q.c q.v=q.l) (hN : boardStart k t≤nV) (hxy : x≠y) (hyv : y≠v) (hxv : x≠v)
    {U A : Finset V} (hU : U∈q.P t) (hA : A∈q.P t)
    (hX : X ⊆ q.P t) (hX' : (q.P t).card<4*X.card)
    (hE₁ : insert x (insert y U)∈H) (hE₂ : insert y (insert v A)∈H)
    (hRest : Disjoint q.R ({x,y,v} : Finset V))
    (hST : Disjoint U A)
    (hRow : ∀ Z ∈ X, insert x (insert v Z) ∈ H)
    (hEligible : ∀ u ∈ ({x,y,v} : Finset V), TraceEligible H q.c t u (Balance.sides q.l q.r) L)
    (hScale : deckScale k*(3*z+2*(t+2)*L+2*(t+2))<nV) :
    copy J H := by
  have hk : t<p := by have := q.room; rw [Fintype.card_fin] at this; omega
  have hh := (board_P_lower q p₀ hv).trans_lt hX'
  have hFar := prepared_row_large p₀ q.pos hk hN hh
  refine bridge_with_row p₀ hu hP hLin hb q.pos (by omega) hxy hyv hxv (Balance.side_size q.diff)
    (by rwa [board_P_trace q hv] at hX) hh.le hFar hE₁ hE₂ ?_ ?_ hST hRow hEligible hScale
  · exact hRest.mono_left (q.subsetP hU)
  exact hRest.mono_left (q.subsetP hA)

theorem grid_triple_disjoint (hx : x ∈ q.A) (hy : y ∈ q.B) :
    Disjoint q.R ({q.v,x,y} : Finset V) := by
  apply disjoint_left.mpr
  intro u hu hT
  simp only [mem_insert,mem_singleton] at hT
  rcases hT with rfl|rfl|rfl
  · exact q.old_mem.mp (q.Rsub hu) rfl
  · exact disjoint_left.mp q.AR hx hu
  exact disjoint_left.mp q.BR hy hu

theorem grid_eligible_xy (hv : q.c q.v=q.l) (hh : LinearHub H q.c t q.v q.r L)
    (hx : x∈q.A) (hy : y∈q.B) : ∀ u∈({q.v,x,y} : Finset V),
      TraceEligible H q.c t u (Balance.sides q.l q.r) L := by
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · simpa only [hv] using hh.hub
  · exact (hh.normal u (q.old_mem.mp (q.left.mp hx).1)).mono (fun i hi =>
      mem_erase.mpr ⟨fun h => (Balance.side_mem.mp hi).1 (h.trans (q.left.mp hx).2),mem_univ _⟩) le_rfl
  exact (hh.normal u (q.old_mem.mp (q.right.mp hy).1)).mono (fun i hi =>
    mem_erase.mpr ⟨fun h => (Balance.side_mem.mp hi).2 (h.trans (q.right.mp hy).2),mem_univ _⟩) le_rfl

theorem LinearHub.splittable (hH : LinearHub H q.c t q.v q.r L)
    (p₀ : PreparedLinear H q.c t z) (hu : Uniform H (t+2)) (hv : q.c q.v=q.l)
    (hJ : Uniform J (t+2)) (hLin : linearCore J) (hJE : J.Nonempty)
    (hW : Fintype.card W=k+1) (hf : ¬copy J H)
    (hScale : deckScale k*(3*z+2*(t+2)*L+2*(t+2))<nV) :
    q.LinearSplit H := by
  have hOld : outside H q.v ⊆ q.base := by
    intro E he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    refine mt.mpr ⟨fun u hu => q.old_mem.mpr (fun h => hn (h ▸ hu)),hu _ he,?_⟩
    intro x hx y hy hc
    by_contra h
    exact (hH.conflicts E he x hx y hy h hc).elim (fun e => hn (e ▸ hx)) (fun e => hn (e ▸ hy))
  have hLink : q.good (family H q.v) := by
    intro E he
    obtain ⟨hn,hF⟩ := mem_family.mp he
    refine mt.mpr ⟨fun u hu => q.old_mem.mpr (fun h => hn (h ▸ hu)),link_uniform hu q.v E he,?_⟩
    intro x hx y hy hc
    by_contra h
    exact (hH.conflicts _ hF x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) h hc).elim
      (fun e => hn (e ▸ hx)) (fun e => hn (e ▸ hy))
  refine ⟨hOld,hLink,?_⟩
  intro E he x hx hx' y hy hy'
  apply hf
  have hEl (u) (hu : u∈insert q.v E) :
      TraceEligible H q.c t u (if u=q.v then Balance.sides q.l q.r else
        if q.c u=q.l then Balance.sides q.l q.r else univ.erase (q.c u)) L := by
    by_cases h : u=q.v
    · subst u
      simpa only [if_pos rfl,hv] using hH.hub
    rw [if_neg h]
    by_cases hColor : q.c u=q.l
    · rw [if_pos hColor]
      exact (hH.normal u h).mono (fun j hj => mem_erase.mpr
        ⟨fun h => (Balance.side_mem.mp hj).1 (h.trans hColor),mem_univ _⟩) le_rfl
    rw [if_neg hColor]
    exact hH.normal u h
  exact copy_on_mixed_seed q p₀ hu hJ hLin hJE hW he (hLink he)
    ((q.left.mp hx').2 ▸ mem_image_of_mem _ hx) ((q.right.mp hy').2 ▸ mem_image_of_mem _ hy) hEl hScale

theorem linear_all_hits (h : q.LinearSplit H) (hNon : ¬Strong k H) :
    q.hits (family H q.v) := by
  intro i
  by_contra! hI
  let f (x : V) := if x=q.v then i else q.c x
  apply hNon
  refine ⟨f,?_⟩
  intro E he x hx y hy heq
  by_cases hv : q.v∈E
  · let F := E.erase q.v
    have hF : F∈family H q.v := mem_family.mpr ⟨notMem_erase _ _,by rwa [insert_erase hv]⟩
    have hNo (x) (hx : x∈F) : q.c x≠i := fun eq => hI x
      (part_mem.mpr ⟨(mt.mp (h.link hF)).1 hx,eq⟩) F hF hx
    by_cases hx' : x=q.v <;> by_cases hy' : y=q.v
    · exact hx'.trans hy'.symm
    · have h₁ : y∈F := mem_erase.mpr ⟨hy',hy⟩
      exact (hNo y h₁ (by simpa only [f,if_pos hx',if_neg hy',eq_comm] using heq)).elim
    · have h₁ : x∈F := mem_erase.mpr ⟨hx',hx⟩
      exact (hNo x h₁ (by simpa only [f,if_neg hx',if_pos hy'] using heq)).elim
    exact (mt.mp (h.link hF)).2.2 (mem_erase.mpr ⟨hx',hx⟩) (mem_erase.mpr ⟨hy',hy⟩)
      (by simpa only [f,if_neg hx',if_neg hy'] using heq)
  have hx' : x≠q.v := fun e => hv (e ▸ hx)
  have hy' : y≠q.v := fun e => hv (e ▸ hy)
  exact (mt.mp (h.old (mem_filter.mpr ⟨he,hv⟩))).2.2 hx hy
    (by simpa only [f,if_neg hx',if_neg hy'] using heq)

theorem hub_row_rules (hH : LinearHub H q.c t q.v q.r L) (hs : q.LinearSplit H)
    (p₀ : PreparedLinear H q.c t z) (hu : Uniform H (t+2)) (hv : q.c q.v=q.l)
    (hP : CorePair J k t a b) (hLin : linearCore J) (hb : deg J {b}≤1) (hf : ¬copy J H)
    (hNon : ¬Strong k H) (hN : boardStart k t≤nV)
    (hScale : deckScale k*(3*z+2*(t+2)*L+2*(t+2))<nV) :
    q.LinearRows H ((q.P t).card/4) := by
  let Q := (q.P t).card
  have hActive := linear_all_hits hs hNon
  have hActLeft : ∃ x∈q.A, (q.ray H x).Nonempty := by
    obtain ⟨x,hx,E,he,hx'⟩ := hActive q.l
    exact ⟨x,hx,E.erase x,linear_left_ray hs.link he hx hx' (hs.split E he x hx' hx)⟩
  have hActRight : ∃ y∈q.B, (q.ray H y).Nonempty := by
    obtain ⟨y,hy,E,he,hy'⟩ := hActive q.r
    refine ⟨y,hy,E.erase y,?_⟩
    rw [← ray_swap]
    exact linear_left_ray hs.swap.link he hy hy' (hs.swap.split E he y hy' hy)
  have hP₁ {x : V} {E : Finset V} (he : E∈q.ray H x) : insert q.v (insert x E)∈H :=
    (mem_family.mp (mem_filter.mp he).2).2
  have hP₂ {x y : V} {E : Finset V} (he : E∈q.row H x y) : insert x (insert y E)∈H :=
    (mem_filter.mp he).2
  have hDis {x y : V} (hx : x∈q.A) (hy : y∈q.B) :
       q.v≠x ∧ q.v≠y ∧ x≠y := ⟨(q.old_mem.mp (q.left.mp hx).1).symm,
       (q.old_mem.mp (q.right.mp hy).1).symm,fun h => disjoint_left.mp q.AB hx (h.symm ▸ hy)⟩
  have hSmallOld (x) (hx : x∈q.A) (y) (hy : y∈q.B)
      (hn : ¬intersectingRows (q.ray H x) (q.ray H y)) : 4*(q.row H x y).card≤Q := by
    unfold intersectingRows at hn
    push Not at hn
    obtain ⟨U,hU,A,hA,hUA⟩ := hn
    by_contra! h
    obtain ⟨h1,h2,h3⟩ := hDis hx hy
    have hSwap : ({x,q.v,y} : Finset V)={q.v,x,y} := insert_comm _ _ _
    apply hf
    refine grid_bridge p₀ hu hP hLin hb hv hN h1.symm h2 h3 (q.ray_sub H x hU)
      (q.ray_sub H y hA) (filter_subset _ _) h ?_ (hP₁ hA)
      (hSwap.symm ▸ grid_triple_disjoint hx hy) hUA (fun _ he => hP₂ he)
      (hSwap.symm ▸ grid_eligible_xy hv hH hx hy) hScale
    rw [insert_comm]
    exact hP₁ hU
  have hPaid (x) (hx : x∈q.A) (y) (hy : y∈q.B)
      (hn : ¬intersectingRows (q.ray H x) (q.ray H y)) : 2*(Q/4)≤q.debt H x y := by
    have hh := hSmallOld x hx y hy hn
    have hR := q.row_debt H x y
    change (q.row H x y).card+q.debt H x y=Q at hR
    omega
  have hLargeLeft (x) (hx : x∈q.A) (y) (hy : y∈q.B)
      (hl : Q<4*(q.ray H x).card) : q.row H x y⊆q.against (q.ray H y) := by
    intro U hU
    refine mem_filter.mpr ⟨(mem_filter.mp hU).1,?_⟩
    intro A hA
    by_contra! hUA
    obtain ⟨h1,h2,h3⟩ := hDis hx hy
    have hSwap : ({x,y,q.v} : Finset V)={q.v,x,y} := by ext u; simp only [mem_insert,mem_singleton]; tauto
    apply hf
    refine grid_bridge p₀ hu hP hLin hb hv hN h3 h2.symm h1.symm
      (mem_filter.mp hU).1 (q.ray_sub H y hA) (q.ray_sub H x) hl (hP₂ hU) ?_
      (hSwap.symm ▸ grid_triple_disjoint hx hy) hUA ?_
      (hSwap.symm ▸ grid_eligible_xy hv hH hx hy) hScale
    · rw [insert_comm]
      exact hP₁ hA
    intro Z hZ
    rw [insert_comm]
    exact hP₁ hZ
  have hLargeRight (x) (hx : x∈q.A) (y) (hy : y∈q.B)
      (hl : Q<4*(q.ray H y).card) : q.row H x y⊆q.against (q.ray H x) := by
    intro U hU
    refine mem_filter.mpr ⟨(mem_filter.mp hU).1,?_⟩
    intro A hA
    by_contra! hUA
    obtain ⟨h1,h2,h3⟩ := hDis hx hy
    have hSwap : ({y,x,q.v} : Finset V)={q.v,x,y} := by ext u; simp only [mem_insert,mem_singleton]; tauto
    apply hf
    refine grid_bridge p₀ hu hP hLin hb hv hN h3.symm h1.symm h2.symm
      (mem_filter.mp hU).1 (q.ray_sub H x hA) (q.ray_sub H y) hl ?_ ?_
      (hSwap.symm ▸ grid_triple_disjoint hx hy) hUA ?_
      (hSwap.symm ▸ grid_eligible_xy hv hH hx hy) hScale
    · rw [insert_comm]; exact hP₂ hU
    · rw [insert_comm]; exact hP₁ hA
    intro Z hZ
    rw [insert_comm]
    exact hP₁ hZ
  have hFee (x y : V) (S : Graph V) (h : q.row H x y⊆S) :
      Q≤S.card+q.debt H x y := by
    exact (q.row_debt H x y).symm.le.trans (Nat.add_le_add_right (card_le_card h) _)
  refine ⟨hActLeft,hActRight,?_,?_,hPaid⟩
  · intro x hx y hy
    by_cases h : Q<4*(q.ray H x).card
    · exact (card_le_card (q.ray_sub H x)).trans (hFee x y _ (hLargeLeft x hx y hy h))
    by_cases h' : intersectingRows (q.ray H x) (q.ray H y)
    · exact (card_le_card (fun E he => mem_filter.mpr ⟨q.ray_sub H x he,h' E he⟩)).trans (Nat.le_add_right _ _)
    have := hPaid x hx y hy h'
    omega
  · intro x hx y hy
    by_cases h : Q<4*(q.ray H y).card
    · exact (card_le_card (q.ray_sub H y)).trans (hFee x y _ (hLargeRight x hx y hy h))
    by_cases h' : intersectingRows (q.ray H y) (q.ray H x)
    · exact (card_le_card (fun E he => mem_filter.mpr ⟨q.ray_sub H y he,h' E he⟩)).trans (Nat.le_add_right _ _)
    have := hPaid x hx y hy (fun h => h' h.flip)
    omega

end GeneralExtension
end


section
open Finset Turan Faces QLayer ManyParts ManyParts.Grid
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : Graph V} {J : Graph W} {x y w : V} {a b : W}
variable {p t z L m d : ℕ} {q : Grid V (Fin (p+2)) t}
local notation "nV" => Fintype.card V
local notation "k" => (p+2)

theorem side_trace_card (q : Grid V (Fin k) t) :
    q.sideTrace.card=(q.P (t+1)).card+q.B.card*(q.P t).card := by
  have hsep : Disjoint (front q.B (q.P t)) (q.P (t+1)) := front_sep (q.DB (Subset.rfl))
  have hEq : q.sideTrace=q.P (t+1) ∪ front q.B (q.P t) := by
    ext E
    constructor
    · intro he
      obtain ⟨hs,hc,hi⟩ := mt.mp he
      by_cases hb : ∃ v∈E, v∈q.B
      · obtain ⟨v,hv,hv'⟩ := hb
        refine mem_union_right _ (front_mem.mpr ⟨v,hv',E.erase v,mt.mpr
          ⟨?_,by rw [card_erase_of_mem hv,hc,Nat.add_sub_cancel],hi.mono (erase_subset _ _)⟩,(insert_erase hv).symm⟩)
        intro u hu
        obtain ⟨hn,hu'⟩ := mem_erase.mp hu
        exact q.rest.mpr ⟨(mem_filter.mp (hs hu')).1,(mem_filter.mp (hs hu')).2,
          fun eq => hn (hi hu' hv (eq.trans (q.right.mp hv').2.symm))⟩
      push Not at hb
      exact mem_union_left _ (mt.mpr ⟨fun v hv => q.rest.mpr
        ⟨(mem_filter.mp (hs hv)).1,(mem_filter.mp (hs hv)).2,
          fun he => hb v hv (q.right.mpr ⟨(mem_filter.mp (hs hv)).1,he⟩)⟩,hc,hi⟩)
    · intro he
      rcases mem_union.mp he with h|h
      · exact mt.mpr ⟨fun v hv => mem_filter.mpr
          ⟨(q.rest.mp ((mt.mp h).1 hv)).1,(q.rest.mp ((mt.mp h).1 hv)).2.1⟩,(mt.mp h).2⟩
      obtain ⟨v,hv,Z,hZ,rfl⟩ := front_mem.mp h
      have hne : q.c v≠q.l := fun h => q.diff (h.symm.trans (q.right.mp hv).2)
      exact mt.mpr ⟨insert_subset (mem_filter.mpr ⟨(q.right.mp hv).1,hne⟩) (fun u hu =>
        mem_filter.mpr ⟨(q.rest.mp (q.subsetP hZ hu)).1,(q.rest.mp (q.subsetP hZ hu)).2.1⟩),
        (mt.mp (q.oneB hv hZ)).2⟩
  rw [hEq,card_union_of_disjoint hsep.symm,front_count (q.DB (Subset.rfl))]

theorem family_base_left (q : Grid V (Fin k) t) (hy : y∈q.A) : family q.base y=q.sideTrace := by
  ext E
  constructor
  · intro h
    obtain ⟨hn,he⟩ := mem_family.mp h
    obtain ⟨hs,hc,hi⟩ := mt.mp he
    refine mt.mpr ⟨?_,by rw [card_insert_of_notMem hn] at hc; omega,hi.mono (subset_insert _ _)⟩
    intro x hx
    exact mem_filter.mpr ⟨hs (mem_insert_of_mem hx),fun heq =>
      hn ((hi (mem_insert_of_mem hx) (mem_insert_self _ _) (heq.trans (q.left.mp hy).2.symm)) ▸ hx)⟩
  · intro he
    obtain ⟨hs,hc,hi⟩ := mt.mp he
    have hne : q.c y∉(q.old.filter (fun x => q.c x≠q.l)).image q.c := by
      intro h
      obtain ⟨x,hx,h⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2 (h.trans (q.left.mp hy).2)
    exact mem_family.mpr ⟨fun h => (mem_filter.mp (hs h)).2 (q.left.mp hy).2,
      addone he (q.left.mp hy).1 (filter_subset _ _) hne⟩

theorem LinearPair.clean (h : LinearPair H q.c t q.v y q.r L) (hu : Uniform H (t+2)) :
    outside H q.v ⊆ q.base := by
  intro E he
  obtain ⟨he,hn⟩ := mem_filter.mp he
  refine mt.mpr ⟨fun u hu => q.old_mem.mpr (fun h => hn (h ▸ hu)),hu _ he,?_⟩
  intro x hx y' hy hc
  by_contra hh
  have h' := h.conflicts E he x hx y' hy hh hc
  have hv : q.v∈({x,y'} : Finset V) := h'.symm ▸ mem_insert_self _ _
  simp only [mem_insert,mem_singleton] at hv
  exact hv.elim (fun h => hn (h.symm ▸ hx)) (fun h => hn (h.symm ▸ hy))

theorem pair_link_good (h : LinearPair H q.c t q.v y q.r L) (hu : Uniform H (t+2)) :
    q.good (family H q.v) := by
  intro E he
  obtain ⟨hn,hF⟩ := mem_family.mp he
  refine mt.mpr ⟨fun u hu => q.old_mem.mpr (fun h => hn (h ▸ hu)),link_uniform hu q.v E he,?_⟩
  intro x hx y' hy hc
  by_contra hh
  have h' := h.conflicts _ hF x (mem_insert_of_mem hx) y' (mem_insert_of_mem hy) hh hc
  have hv : q.v∈({x,y'} : Finset V) := h'.symm ▸ mem_insert_self _ _
  simp only [mem_insert,mem_singleton] at hv
  exact hv.elim (fun h => hn (h.symm ▸ hx)) (fun h => hn (h.symm ▸ hy))

theorem pair_x_side (h : LinearPair H q.c t q.v y q.r L) (hu : Uniform H (t+2)) (hv : q.c q.v=q.l) :
    exclusive H q.v y⊆q.sideTrace := by
  intro E he
  obtain ⟨hn,hn',hE⟩ := (exclusive_mem h.pair_ne).mp he
  obtain ⟨hS,hC,hI⟩ := mt.mp (pair_link_good h hu (mem_family.mpr ⟨hn,hE⟩))
  refine mt.mpr ⟨?_,hC,hI⟩
  intro w hw
  refine mem_filter.mpr ⟨hS hw,?_⟩
  intro hc
  have hq : q.v≠w := fun e => hn (e.symm ▸ hw)
  have hi := h.conflicts _ hE _ (mem_insert_self _ _) _ (mem_insert_of_mem hw) hq (hv.trans hc.symm)
  have hy : y∈({q.v,w} : Finset V) := hi.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hy
  exact hy.elim h.pair_ne.symm (fun h => hn' (h.symm ▸ hw))

theorem pair_y_side (h : LinearPair H q.c t q.v y q.r L) (hu : Uniform H (t+2)) (hy : y∈q.A) :
    exclusive H y q.v⊆q.sideTrace := by
  rw [← family_base_left q hy]
  intro E he
  obtain ⟨hn,hn',hE⟩ := (exclusive_mem h.pair_ne.symm).mp he
  exact mem_family.mpr ⟨hn,h.clean hu (mem_filter.mpr ⟨hE,by
    rw [mem_insert,not_or]
    exact ⟨h.pair_ne,hn'⟩⟩)⟩

theorem pair_shared_P (h : LinearPair H q.c t q.v y q.r L)
    (p₀ : PreparedLinear H q.c t z) (hu : Uniform H (t+2)) (hv : q.c q.v=q.l)
    (hJ : Uniform J (t+2)) (hLin : linearCore J) (hJE : J.Nonempty)
    (hW : Fintype.card W=k+1) (hf : ¬copy J H)
    (hScale : deckScale k*(3*z+2*(t+2)*L+2*(t+2))<nV) :
    shared H q.v y⊆q.P t := by
  intro T hT
  have hy : y∈q.A := q.left.mpr ⟨q.old_mem.mpr h.pair_ne.symm,h.same.symm.trans hv⟩
  have hColorY := (q.left.mp hy).2
  obtain ⟨hn₁,hn₂,he⟩ := (shared_mem h.pair_ne).mp hT
  have hV : q.v∉insert y T := fun hh => (mem_insert.mp hh).elim h.pair_ne hn₁
  have hU : insert y T∈family H q.v := mem_family.mpr ⟨hV,he⟩
  obtain ⟨hSub,hC,hI⟩ := mt.mp (pair_link_good h hu hU)
  rw [card_insert_of_notMem hn₂] at hC
  refine mt.mpr ⟨?_ ,by omega,hI.mono (subset_insert _ _)⟩
  intro u huT
  have hNl : q.c u≠q.l := fun eq => hn₂ ((hI (mem_insert_of_mem huT) (mem_insert_self _ _) (eq.trans hColorY.symm)) ▸ huT)
  refine q.rest.mpr ⟨hSub (mem_insert_of_mem huT),hNl,?_⟩
  intro hR
  apply hf
  have hEl (w) (hw : w∈insert q.v (insert y T)) :
      TraceEligible H q.c t w (if w=q.v then Balance.sides q.l q.r else
        if q.c w=q.l then Balance.sides q.l q.r else univ.erase (q.c w)) L := by
    by_cases h₁ : w=q.v
    · subst w
      simpa only [if_pos rfl,hv] using h.left
    rw [if_neg h₁]
    by_cases h₂ : w=y
    · subst w
      simpa only [if_pos hColorY,hv] using h.right
    have hn' : q.c w≠q.l := fun e => h₂ (hI ((mem_insert.mp hw).resolve_left h₁) (mem_insert_self _ _) (e.trans hColorY.symm))
    rw [if_neg hn']
    exact h.normal w h₁ h₂
  exact copy_on_mixed_seed q p₀ hu hJ hLin hJE hW hU (pair_link_good h hu hU)
    (hColorY ▸ mem_image_of_mem _ (mem_insert_self _ _)) (hR ▸ mem_image_of_mem _ (mem_insert_of_mem huT)) hEl hScale

theorem pair_row_obstruction (h : LinearPair H q.c t q.v y q.r L)
    (p₀ : PreparedLinear H q.c t z) (hu : Uniform H (t+2)) (hv : q.c q.v=q.l)
    (hP : CorePair J k t a b) (hLin : linearCore J) (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (hf : ¬copy J H) (hN : boardStart k t≤nV)
    (hZ : shared H q.v y⊆q.P t)
    (hScale : deckScale k*(3*z+2*(t+2)*L+2*(t+2))<nV)
    (hw : w∈q.B) (hR : (q.P t).card < (q.row H q.v w).card+(q.row H y w).card) :
    intersectingRows (if (q.row H q.v w).card≤(q.row H y w).card then q.row H q.v w else q.row H y w)
      (shared H q.v y) := by
  have hy : y∈q.A := q.left.mpr ⟨q.old_mem.mpr h.pair_ne.symm,h.same.symm.trans hv⟩
  have h₁ : y≠w := fun h => disjoint_left.mp q.AB hy (h.symm ▸ hw)
  have h₂ : q.v≠w := (q.old_mem.mp (q.right.mp hw).1).symm
  have hC : ∀ u∈({q.v,y,w} : Finset V), TraceEligible H q.c t u (Balance.sides q.l q.r) L := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · simpa only [hv] using h.left
    · simpa only [hv] using h.right
    exact (h.normal u h₂.symm h₁.symm).mono (fun i hi =>
      mem_erase.mpr ⟨fun e => (Balance.side_mem.mp hi).2 (e.trans (q.right.mp hw).2),mem_univ _⟩) le_rfl
  split
  · rename_i hSm
    intro E hE Z hZ'
    by_contra! hD
    have h₃ : ({y,q.v,w} : Finset V)={q.v,y,w} := insert_comm _ _ _
    have hp : CorePair J k t b a :=
      ⟨hP.uniform,hP.card_ground,hP.distinct.symm,(by simpa only [Finset.pair_comm b a] using hP.separate),
        hP.right_charge,hP.left_charge⟩
    apply hf
    refine grid_bridge (X:=q.row H y w) p₀ hu hp hLin hA hv hN h.pair_ne.symm h₂ h₁ (hZ hZ') (mem_filter.mp hE).1 (filter_subset _ _)
      (by omega) ?_ (mem_filter.mp hE).2
      (h₃.symm ▸ grid_triple_disjoint hy hw) hD.symm (fun _ h => (mem_filter.mp h).2) (h₃.symm ▸ hC) hScale
    rw [insert_comm]
    exact ((shared_mem h.pair_ne).mp hZ').2.2
  · rename_i hSm
    intro E hE Z hZ'
    by_contra! hD
    apply hf
    exact grid_bridge (X:=q.row H q.v w) p₀ hu hP hLin hB hv hN h.pair_ne h₁ h₂ (hZ hZ') (mem_filter.mp hE).1
      (filter_subset _ _) (by omega) ((shared_mem h.pair_ne).mp hZ').2.2 (mem_filter.mp hE).2
      (grid_triple_disjoint hy hw) hD.symm (fun _ h => (mem_filter.mp h).2) hC hScale

theorem pair_count (h : LinearPair H q.c t q.v y q.r L) (hu : Uniform H (t+2)) (hv : q.c q.v=q.l)
    (hB : q.Budget 1 d) (hR : q.Room m)
    (hZ : shared H q.v y⊆q.P t)
    (hRow : ∀ w∈q.B, (q.P t).card < (q.row H q.v w).card+(q.row H y w).card →
      intersectingRows (if (q.row H q.v w).card≤(q.row H y w).card then q.row H q.v w else q.row H y w)
        (shared H q.v y)) :
    H.card≤q.base.card+(q.P (t+1)).card+d := by
  have hy : y∈q.A := q.left.mpr ⟨q.old_mem.mpr h.pair_ne.symm,h.same.symm.trans hv⟩
  have hZ' : (shared H q.v y).Nonempty := by
    obtain ⟨E,hE,hx,hy⟩ := h.seen
    let W := (E.erase q.v).erase y
    have hw₁ : q.v ∉ W := fun h => notMem_erase _ _ (mem_erase.mp h).2
    have hw₂ : y∉W := notMem_erase _ _
    have hY : y∈E.erase q.v := mem_erase.mpr ⟨h.pair_ne.symm,hy⟩
    refine ⟨W,(shared_mem h.pair_ne).mpr ⟨hw₁,hw₂,?_⟩⟩
    change insert q.v (insert y ((E.erase q.v).erase y))∈H
    rwa [insert_erase hY,insert_erase hx]
  have hRemain : pairRest H q.v y⊆outside q.base y := by
    intro E he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h.clean hu he,hx⟩
  have h₁ := card_le_card hRemain
  have h₂ := split_degree q.base y
  rw [← family_card,family_base_left q hy,side_trace_card] at h₂
  have hSum := bound_with_one_identification hR hB hZ hZ'
    (row₁:=q.row H q.v) (row₂:=q.row H y) (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _) hRow
  have hEx₁ := side_trace_split (pair_x_side h hu hv)
  have hEx₂ := side_trace_split (pair_y_side h hu hy)
  have hNV : q.v∉q.R := fun h => q.old_mem.mp (q.Rsub h) rfl
  have hWV (w) (hw : w∈q.B) : q.v≠w := (q.old_mem.mp (q.right.mp hw).1).symm
  have hWY (w) (hw : w∈q.B) : y≠w := fun h => disjoint_left.mp q.AB hy (h.symm ▸ hw)
  have hExRow (w) (hw : w∈q.B) :
      q.row (front {q.v} (exclusive H q.v y)) q.v w=q.row H q.v w := by
    rw [row_of_front hNV (hWV w hw) (fun E he => ((exclusive_mem h.pair_ne).mp he).1)]
    apply filter_congr
    intro E he
    rw [exclusive_mem h.pair_ne]
    have hn₁ : q.v∉insert w E := fun h => (mem_insert.mp h).elim (hWV w hw) (fun h => hNV (q.subsetP he h))
    have hn₂ : y∉insert w E := fun h => (mem_insert.mp h).elim (hWY w hw)
      (fun hh => disjoint_left.mp q.AR hy (q.subsetP he hh))
    simp [hn₁,hn₂]
  have hExRow' (w) (hw : w∈q.B) :
      q.row (front {q.v} (exclusive H y q.v)) q.v w=q.row H y w := by
    rw [row_of_front hNV (hWV w hw) (fun E he => ((exclusive_mem h.pair_ne.symm).mp he).2.1)]
    apply filter_congr
    intro E he
    rw [exclusive_mem h.pair_ne.symm]
    have hn₁ : q.v∉insert w E := fun h => (mem_insert.mp h).elim (hWV w hw) (fun h => hNV (q.subsetP he h))
    have hn₂ : y∉insert w E := fun h => (mem_insert.mp h).elim (hWY w hw)
      (fun hh => disjoint_left.mp q.AR hy (q.subsetP he hh))
    simp [hn₁,hn₂]
  rw [sum_congr rfl (fun w hw => congrArg Finset.card (hExRow w hw))] at hEx₁
  rw [sum_congr rfl (fun w hw => congrArg Finset.card (hExRow' w hw))] at hEx₂
  have hFinal := break_pair H h.pair_ne
  omega

end GeneralExtension
end


section
open Finset Turan Faces ManyParts QLayer PartiteEdit
namespace GeneralExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {J : Graph W} {H : Graph V} {a b : W}
variable {p t n z : ℕ} {c : V → Fin (p+2)}
local notation "k" => (p+2)

theorem prepared_exact_upper (p₀ : PreparedLinear H c t z) (hP : CorePair J k t a b)
    (ht : 1≤t) (hp : t<p) (hLin : linearCore J) (hJE : J.Nonempty)
    (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (hu : Uniform H (t+2)) (hf : ¬copy J H) (hn : ¬Strong k H)
    (hOrd : ∀ m≥Fintype.card V-3, ex (t+2) m (forbid J) ≤ turan k (t+2) m)
    (hHigh : turan k (t+2) (Fintype.card V) ≤ H.card+lead k t (Fintype.card V)+
      (smallError k t+(t+1))*(Fintype.card V)^t)
    (hErr : deletionError k t≤z) {U G M : ℕ} (hzu : z≤U)
    (hgu : G+eligibilityFactor k t*fullTraceFee k t*z≤U)
    (hmg : Fintype.card V≤M*G) (hglo : G≤Fintype.card V/k-z)
    (hN : 2*(2*k)^t*reserve k (t+2)≤Fintype.card V)
    (hFirst : (2*k)^(t+1)*(2*(soloFee k t*U)+conflictFee k t*z)<Fintype.card V)
    (hSecond : (2*k)^(t+1)*(M^k*(2*vertexFee k t+1+2+
        4*((k-1).choose (t+1)*(2*k)^k)+rate k t*(t+1)))*z<Fintype.card V)
    (hBoard : boardStart k t≤Fintype.card V) (hBal : Balance.start p t≤Fintype.card V-1)
    (hScale : deckScale k*(3*z+2*(t+2)*(layoutFee k t*U)+2*(t+2))<Fintype.card V) :
    H.card≤Balance.answer p t 1 (Fintype.card V-1) := by
  have hk : t+2<k := by omega
  obtain ⟨v,i,hHub⟩ | ⟨x,y,i,hPair⟩ := linear_layout p₀ hu hP hf hn ht hk hA hB hOrd hHigh hErr hzu
    hgu hmg hglo hN hFirst hSecond
  · let q := linearBoard p₀ ht hp hBoard v hHub.distinct
    have hs := hHub.splittable (q:=q) p₀ hu rfl hP.uniform hLin hJE hP.card_ground hf hScale
    have hR := prepared_board_room p₀ ht hp hBoard v hHub.distinct
    obtain ⟨d,hd,hB'⟩ := q.budget hBal 1
    have hRows := hub_row_rules (q:=q) hHub hs p₀ hu rfl hP hLin hB hf hn hBoard hScale
    have hCut : t*(Fintype.card V)^(t-1)≤(q.P t).card/4 := by
      by_contra! h
      have hlt : (q.P t).card<4*(t*(Fintype.card V)^(t-1)) := by omega
      have hstep := prepared_row_large p₀ ht hp hBoard ((board_P_lower q p₀ rfl).trans_lt hlt)
      nlinarith only [hstep,Nat.zero_le ((Fintype.card V)^(t-1))]
    exact (hs.exact_upper hR hB' hRows hCut).trans_eq hd
  · let q := linearBoard p₀ ht hp hBoard x hPair.distinct
    obtain ⟨d,hd,hB'⟩ := q.budget hBal 1
    have hR := prepared_board_room p₀ ht hp hBoard x hPair.distinct
    have hZ := pair_shared_P (q:=q) hPair p₀ hu rfl hP.uniform hLin hJE hP.card_ground hf hScale
    have hRows (w) (hw : w∈q.B) := pair_row_obstruction (q:=q) hPair p₀ hu rfl hP hLin hA hB hf
      hBoard hZ hScale hw
    exact (pair_count hPair hu rfl hB' hR hZ hRows).trans_eq hd

theorem enough_for_linear (hP : CorePair J k t a b) (ht : 1≤t) (hp : t<p)
    (hLin : linearCore J) (hJE : J.Nonempty) (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (hOrd : TuranEventually J k t) (hSt : Stable (forbid J) k t) :
    ∃ N, ∀ (V : Type) [Fintype V] [DecidableEq V], ∀ (H : Graph V), N≤Fintype.card V →
      Uniform H (t+2) → ¬copy J H → ¬Strong k H →
      turan k (t+2) (Fintype.card V) ≤ H.card+lead k t (Fintype.card V)+
        (smallError k t+(t+1))*(Fintype.card V)^t →
      H.card≤Balance.answer p t 1 (Fintype.card V-1) := by
  let F := eligibilityFactor k t*fullTraceFee k t
  let A := deckScale k*(4+2*(t+2)*layoutFee k t)
  let B := (2*k)^(t+1)*(2*soloFee k t+conflictFee k t)
  let P := A+B+2*k+1
  let M := 8*P
  let C := (2*k)^(t+1)*(M^k*(2*vertexFee k t+1+2+
        4*((k-1).choose (t+1)*(2*k)^k)+rate k t*(t+1)))
  let P₀ := 4*P*(F+1)+C+1
  have hk : t+2<k := by omega
  have hPp : 0<P := by unfold P; omega
  obtain ⟨N₀,hPrep⟩ := prepare_linear hP hA ht hk hOrd hSt P₀
  obtain ⟨N₁,hOrd⟩ := hOrd
  refine ⟨N₀+N₁+3+boardStart k t+Balance.start p t+1+
    2*(2*k)^t*reserve k (t+2)+4*P+P*(2*(t+2)),?_⟩
  intro V' _ _ H' hN hu hf hn hHigh
  let N := Fintype.card V'
  change N₀+N₁+3+boardStart k t+Balance.start p t+1+
    2*(2*k)^t*reserve k (t+2)+4*P+P*(2*(t+2))≤N at hN
  obtain ⟨c,z,p₀,hSmall,hErr⟩ := hPrep V' H' (by change N₀≤N; omega) hu hf hHigh
  change P₀*z≤N at hSmall
  let U := N/P
  let G := N/(4*P)
  have hUp : 2*(t+2)≤U := (Nat.le_div_iff_mul_le hPp).mpr (by rw [mul_comm]; omega)
  have hU : 0<U := by omega
  have hG : 0<G := Nat.div_pos (by omega) (by positivity)
  have hU' : P*U≤N := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hG' : (4*P)*G≤N := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hGM : N≤M*G := by
    have h₁ : N<(G+1)*(4*P) := (Nat.div_lt_iff_lt_mul (by positivity : 0<4*P)).mp (Nat.lt_succ_self _)
    have h₂ := Nat.mul_le_mul_right (4*P) (show G+1≤2*G by omega)
    unfold M
    nlinarith only [h₁,h₂]
  have hzu : z≤U := (Nat.le_div_iff_mul_le hPp).mpr (by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (show P≤P₀ from by unfold P₀; nlinarith only [Nat.zero_le C,Nat.zero_le (P*F)] )).trans hSmall)
  have hgu : G+F*z≤U := (Nat.le_div_iff_mul_le hPp).mpr (by
    have h₁ := Nat.mul_le_mul_right z (show 4*P*(F+1)≤P₀ by unfold P₀; omega)
    have h₂ := h₁.trans hSmall
    nlinarith only [hG',h₂,Nat.zero_le (P*z)])
  have hFirst : (2*k)^(t+1)*(2*(soloFee k t*U)+conflictFee k t*z)<N := by
    have hh := Nat.mul_lt_mul_of_pos_right (show B<P by unfold P; omega) hU
    have hh' := Nat.mul_le_mul_left ((2*k)^(t+1)*conflictFee k t) hzu
    unfold B at hh
    nlinarith only [hh,hh',hU']
  have hSecond : C*z<N := (Nat.mul_lt_mul_of_pos_right (show C<P₀ by unfold P₀; omega) p₀.z_pos).trans_le hSmall
  have hScale : deckScale k*(3*z+2*(t+2)*(layoutFee k t*U)+2*(t+2))<N := by
    have hh := Nat.mul_lt_mul_of_pos_right (show A<P by unfold P; omega) hU
    have h₃ := Nat.mul_le_mul_left (3*deckScale k) hzu
    have h₄ := Nat.mul_le_mul_left (deckScale k) hUp
    unfold A at hh
    nlinarith only [hh,hU',h₃,h₄]
  have hLo : G≤N/k-z := by
    have hPad := (padded_widths (V:=V') p₀.z_pos (by omega : 3≤k) p₀.large).1
    change N≤2*k*(N/k-z) at hPad
    have hP' : 2*k≤4*P := by unfold P; omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*k by positivity)
    exact ((Nat.mul_le_mul_right G hP').trans hG').trans hPad
  exact prepared_exact_upper p₀ hP ht hp hLin hJE hA hB hu hf hn
    (fun m hm => (hOrd m (by change N-3≤m at hm; omega)).le) hHigh hErr
    hzu hgu hGM hLo (by change _≤N; omega) hFirst hSecond
    (by change _≤N; omega) (by change _≤N-1; omega) hScale

theorem exact_linear_eventually (hJ : Uniform J (t+2)) (hLin : linearCore J)
    (hNE : J.Nonempty) (hW : Fintype.card W=p+3)
    (ht : 1≤t) (hp : t<p) (hab : a≠b) (hSep : ∀ E ∈ J, ¬({a,b} : Finset W)⊆E)
    (hA : deg J {a}≤1) (hB : deg J {b}≤1)
    (hOrd : TuranEventually J k t) (hSt : Stable (forbid J) k t) :
    ∃ N, ∀ n≥N, ex (t+2) n (restrictedCopy J)=Balance.answer p t 1 (n-1) := by
  have hc : rate k t ≤ (k-1).choose (t+1) := rate_le_coeff (by omega)
  have hP : CorePair J k t a b := ⟨hJ,hW,hab,hSep,
    (by simpa using (Nat.mul_le_mul_left (rate k t) hA).trans (by simpa using hc)),
    (by simpa using (Nat.mul_le_mul_left (rate k t) hB).trans (by simpa using hc))⟩
  obtain ⟨N,hN⟩ := enough_for_linear hP ht hp hLin hNE hA hB hOrd hSt
  refine ⟨N+2*k+1,?_⟩
  intro n hn
  refine le_antisymm ?_ (linear_formula_lower hLin hW ht hp (by omega))
  classical
  by_cases hex : ((range (2^n+1)).filter (Realized (t+2) n (restrictedCopy J))).Nonempty
  · obtain ⟨m,hm,hEq⟩ := exists_mem_eq_sup _ hex id
    obtain ⟨V',f,d,H',hv,hu,hf,hc⟩ := (mem_filter.mp hm).2
    have hEx : ex (t+2) n (restrictedCopy J)=H'.card := by rw [ex,hEq,id_eq,hc]
    have hH := exp_loss_upper (J:=J) hP.card_ground ht (by omega : t+2≤k) (by omega : 2*k+1≤n)
    have hStrong : ¬Strong k H' := by
      have h := hf.1
      rwa [hP.card_ground,Nat.add_sub_cancel] at h
    have h := hN V' H' (by rw [hv]; omega) hu hf.2 hStrong (by rwa [hv,← hEx])
    rwa [hEx,← hv]
  · simp [ex,not_nonempty_iff_eq_empty.mp hex]

end GeneralExtension
end

#check GeneralExtension.exact_linear_eventually

#print axioms ManyParts.Grid.LinearRows.swap
#print axioms ManyParts.Grid.LinearRows.large_fee
#print axioms ManyParts.Grid.LinearRows.large_ray
#print axioms ManyParts.Grid.LinearRows.small_rays
#print axioms ManyParts.Grid.LinearRows.saved_one
#print axioms ManyParts.Grid.LinearRows.saved_pair
#print axioms ManyParts.Grid.LinearRows.saved_total
#print axioms ManyParts.Grid.LinearRows.bound
#print axioms ManyParts.Grid.bound_with_one_identification
#print axioms GeneralExtension.panel_subset
#print axioms GeneralExtension.choose_panel_for
#print axioms GeneralExtension.copy_from_panel
#print axioms GeneralExtension.combine_on
#print axioms GeneralExtension.pin_core_panel
#print axioms GeneralExtension.third_uncovered
#print axioms GeneralExtension.reps_over_count
#print axioms GeneralExtension.panel_color_size
#print axioms GeneralExtension.choose_panel_over
#print axioms GeneralExtension.panel_weighted_charge
#print axioms GeneralExtension.rate_eq_sub
#print axioms GeneralExtension.panel_charge_all_rich
#print axioms GeneralExtension.core_strong_sum
#print axioms GeneralExtension.core_strong_fee
#print axioms GeneralExtension.strongFee_large
#print axioms GeneralExtension.turan_growth
#print axioms GeneralExtension.near_top_sum
#print axioms GeneralExtension.width_upper_debit
#print axioms GeneralExtension.width_lower_debit
#print axioms GeneralExtension.combine_prescribed
#print axioms GeneralExtension.triple_pair_options
#print axioms GeneralExtension.three_bijection
#print axioms GeneralExtension.panel_seed_ground
#print axioms GeneralExtension.bridge_finish
#print axioms GeneralExtension.three_core_shared
#print axioms GeneralExtension.bridge_copy
#print axioms GeneralExtension.width_in_colors
#print axioms GeneralExtension.trace_part_low
#print axioms GeneralExtension.trace_missing_debit
#print axioms GeneralExtension.trace_missing_degree
#print axioms GeneralExtension.light_part_count
#print axioms GeneralExtension.prepare_linear
#print axioms GeneralExtension.PreparedLinear.positive
#print axioms GeneralExtension.PreparedLinear.degree_ceiling
#print axioms GeneralExtension.PreparedLinear.deficit
#print axioms GeneralExtension.PreparedLinear.conflict_bound
#print axioms GeneralExtension.PreparedLinear.outside_conflict_high
#print axioms GeneralExtension.PreparedLinear.conflict_not_both_high
#print axioms GeneralExtension.PreparedLinear.common_small
#print axioms GeneralExtension.prepared_panel_over
#print axioms GeneralExtension.prepared_panel
#print axioms GeneralExtension.trace_mono
#print axioms GeneralExtension.trace_upper
#print axioms GeneralExtension.color_link_eq
#print axioms GeneralExtension.degrees_by_trace
#print axioms GeneralExtension.split_trace_sets
#print axioms GeneralExtension.full_trace_pair_count
#print axioms GeneralExtension.TraceEligible.mono
#print axioms GeneralExtension.PreparedLinear.trace_eligible
#print axioms GeneralExtension.PreparedLinear.ordinary_eligible
#print axioms GeneralExtension.seed_pair
#print axioms GeneralExtension.seed_pair_inter
#print axioms GeneralExtension.bridge_with_row
#print axioms ManyParts.Grid.LinearSplit.swap
#print axioms ManyParts.Grid.linear_left_ray
#print axioms ManyParts.Grid.LinearSplit.link_bound
#print axioms ManyParts.Grid.LinearSplit.exact_upper
#print axioms ManyParts.Grid.side_trace_split
#print axioms ManyParts.Grid.row_of_front
#print axioms GeneralExtension.PreparedLinear.hub_bounds
#print axioms GeneralExtension.PreparedLinear.pair_trace_bounds
#print axioms GeneralExtension.linear_layout
#print axioms GeneralExtension.width_remove
#print axioms GeneralExtension.board_wide
#print axioms GeneralExtension.prepared_board_room
#print axioms GeneralExtension.board_P_trace
#print axioms GeneralExtension.board_P_lower
#print axioms GeneralExtension.prepared_row_large
#print axioms GeneralExtension.copy_on_mixed_seed
#print axioms GeneralExtension.grid_bridge
#print axioms GeneralExtension.grid_triple_disjoint
#print axioms GeneralExtension.grid_eligible_xy
#print axioms GeneralExtension.LinearHub.splittable
#print axioms GeneralExtension.linear_all_hits
#print axioms GeneralExtension.hub_row_rules
#print axioms GeneralExtension.side_trace_card
#print axioms GeneralExtension.family_base_left
#print axioms GeneralExtension.LinearPair.clean
#print axioms GeneralExtension.pair_link_good
#print axioms GeneralExtension.pair_x_side
#print axioms GeneralExtension.pair_y_side
#print axioms GeneralExtension.pair_shared_P
#print axioms GeneralExtension.pair_row_obstruction
#print axioms GeneralExtension.pair_count
#print axioms GeneralExtension.prepared_exact_upper
#print axioms GeneralExtension.enough_for_linear
#print axioms GeneralExtension.exact_linear_eventually
