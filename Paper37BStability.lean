import Paper37B
import Mathlib.Data.Nat.Choose.Sum

section
open Finset Turan Faces
namespace OrdinaryStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 5500
variable {V : Type} [DecidableEq V] [Fintype V]
variable {k r p t j a b n m d : ℕ} {U A B C W S T E D : Finset V} {F G H : Graph V}
variable {x y z u v : V} {f : V → V} {c : V → Fin k}
local notation "nV" => Fintype.card V
open B43.Upper
variable {q : ℕ}


theorem descending_error (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    n^r ≤ r.factorial*n.choose r+r^2*n^(r-1) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r=0
    · subst r
      simp [Nat.descFactorial_succ]
    have hr' : 1 ≤ r := by omega
    have hh := Nat.mul_le_mul_left n (ih hr')
    rw [show n*n^r=n^(r+1) by rw [pow_succ'],mul_add,mul_left_comm n (r^2),
      show n*n^(r-1)=n^r by rw [← pow_succ',Nat.sub_add_cancel hr']] at hh
    have h₁ := Nat.mul_le_mul_right (n.descFactorial r) (show n ≤ n-r+r by omega)
    have h₂ := Nat.mul_le_mul_left r (Nat.descFactorial_le_pow n r)
    rw [add_mul,← Nat.descFactorial_succ] at h₁
    rw [show r+1-1=r by omega]
    linarith only [hh,h₁,h₂,Nat.zero_le (r*n^r),Nat.zero_le (n^r)]


theorem binomial_pair (a b r j : ℕ) (hj : j ≤ r) :
    r.factorial*(a.choose j*b.choose (r-j)) ≤ r.choose j*(a^j*b^(r-j)) := by
  have hh := Nat.mul_le_mul (Nat.descFactorial_le_pow a j) (Nat.descFactorial_le_pow b (r-j))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at hh
  have hi := Nat.choose_mul_factorial_mul_factorial hj
  calc
    _ = r.choose j*((j.factorial*a.choose j)*((r-j).factorial*b.choose (r-j))) := by rw [← hi]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem odd_power_difference (a b r : ℕ) :
    ((a:ℤ)+b)^r-((b:ℤ)-a)^r =
      2*∑ j ∈ (range (r+1)).filter (fun j => j%2=1),
        (a:ℤ)^j*(b:ℤ)^(r-j)*(r.choose j:ℤ) := by
  rw [show (b:ℤ)-a=-(a:ℤ)+b by ring,add_pow,add_pow,← sum_sub_distrib,sum_filter,mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases h : j%2=1
  · rw [if_pos h]
    have ho : Odd j := by refine ⟨j/2,?_⟩; omega
    rw [ho.neg_pow]
    ring
  rw [if_neg h]
  have he : Even j := by refine ⟨j/2,?_⟩; omega
  rw [he.neg_pow]
  ring

theorem odd_polynomial_bound {a b n l : ℕ} (hs : a+b=n) :
    ((b:ℤ)-a)^(2*l)+2*((2*l).factorial:ℤ)*(OddSets.g l a b:ℤ) ≤ (n:ℤ)^(2*l) := by
  have hc : (n:ℤ)=(a:ℤ)+b := by exact_mod_cast hs.symm
  rw [hc,add_comm,← le_sub_iff_add_le,odd_power_difference,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 2)
  unfold OddSets.g OddSets.count
  push_cast
  simp only [add_zero]
  rw [mul_sum]
  refine sum_le_sum (fun j hj => ?_)
  have h := (Nat.cast_le (α:=ℤ)).mpr (binomial_pair a b (2*l) j (by
    have := mem_range.mp (mem_filter.mp hj).1
    omega))
  push_cast at h
  simpa only [mul_comm ((2*l).choose j:ℤ) ((a:ℤ)^j*(b:ℤ)^(2*l-j))] using h

theorem odd_part_model (A : Finset V) (l : ℕ) :
    OddSets.Parity.oddModel A l 0 = partModel A (2*l) (fun i => i%2=1) := by
  ext E
  simp [OddSets.Parity.oddModel,OddSets.family,partModel,allSets]

theorem odd_sizes {a b n l M : ℕ} (hs : a+b=n) (hl : 2 ≤ l)
    (h : (16*M)^(2*l)*n^(2*l) ≤
      (16*M)^(2*l)*(2*(2*l).factorial*OddSets.g l a b)+n^(2*l)) :
    8*M*(2*(a:ℤ)-n).natAbs ≤ n := by
  have hh := odd_polynomial_bound (l:=l) hs
  have he : Even (2*l) := ⟨l,by omega⟩
  have h₁ := (Nat.cast_le (α:=ℤ)).mpr h
  push_cast at h₁
  have h₂ : (16*(M:ℤ))^(2*l)*((b:ℤ)-a)^(2*l) ≤ (n:ℤ)^(2*l) := by
    have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (16*(M:ℤ))^(2*l))
    linarith only [h₁,hh']
  rw [show 2*(a:ℤ)-n= -((b:ℤ)-a) by omega,Int.natAbs_neg]
  exact (Nat.mul_le_mul_right _ (show 8*M ≤ 16*M by omega)).trans
    (scaled_abs (E:=2*l) (by omega) he (by push_cast; exact h₂))

theorem odd_full_stability {l : ℕ} (hl : 2 ≤ l) (M : ℕ) (hM : 1 ≤ M) :
    ∃ D N : ℕ, 0 < D ∧ ∀ (W : Type) [DecidableEq W] [Fintype W] (H : Graph W),
      N ≤ Fintype.card W → Uniform H (2*l) → PairTriangle.Avoid H l →
      D*OddSets.Parity.optimum l (Fintype.card W) ≤ D*H.card+(Fintype.card W)^(2*l) →
      ∃ A : Finset W, OddSets.g l A.card ((univ \ A).card)=OddSets.Parity.optimum l (Fintype.card W) ∧
        M*editDistance H (OddSets.Parity.oddModel A l 0) ≤ (Fintype.card W)^(2*l) := by
  let r := 2*l
  let B := 2*r.factorial
  let X := (16*M)^r
  let P := 16*X*B+2*M
  let z := r.choose l
  let D := 4*P*(z+1)*z+4*X*B
  let N := 4*l+2+2*P*l*(z+2)+4*X*r^2
  have hr : 1 ≤ r := by unfold r; omega
  have hB : 0 < B := by unfold B; positivity
  have hX : 0 < X := by unfold X; positivity
  have hD : 0<D := by
    unfold D
    exact Nat.add_pos_right _ (by positivity)
  refine ⟨D,N,hD,?_⟩
  intro W _ _ H hn hu hf he
  let n := Fintype.card W
  let opt := OddSets.Parity.optimum l n
  have he' : (4*P*(z+1)*z)*opt ≤ (4*P*(z+1)*z)*H.card+n^r :=
    pressure hD (show 4*P*(z+1)*z ≤ D by unfold D; omega) he
  have hn' : 4*l+2+2*P*l*(z+2) ≤ n := by change N ≤ n at hn; unfold N at hn; omega
  obtain ⟨A,hA⟩ := odd_parity_stability (M:=P) hu hf hl hn' he'
  let T := OddSets.Parity.oddModel A l 0
  have hta : H.card ≤ T.card+editDistance H T := by
    unfold editDistance
    linarith only [card_sdiff_add_card_inter H T,card_le_card (inter_subset_right : H ∩ T ⊆ T),
      Nat.zero_le ((T \ H).card)]
  have hlow : n^r ≤ B*opt+r^2*n^(r-1) := by
    have hh := descending_error n hr
    have hh' := Nat.mul_le_mul_left (r.factorial) (odd_template_lower W l hl (by omega))
    change r.factorial*n.choose r ≤ r.factorial*(2*opt) at hh'
    unfold B
    linarith only [hh,hh']
  have hhT : T.card=OddSets.g l A.card (univ \ A).card := by
    change (OddSets.Parity.oddModel A l 0).card=_
    rw [OddSets.Parity.model_count,card_sdiff_of_subset (subset_univ _),card_univ]
  have hhOpt : T.card ≤ opt := odd_template_upper A l
  have hcard : A.card+(univ \ A).card=n := both_parts_card A
  have hn₀ : 4*X*r^2 ≤ n := by change N ≤ n at hn; unfold N at hn; omega
  have hnear : X*n^r ≤ X*(B*T.card)+n^r := by
    have hp := pressure hD (show 4*X*B ≤ D by unfold D; omega) he
    change 4*X*B*opt ≤ 4*X*B*H.card+n^r at hp
    have hn₁ := Nat.mul_le_mul_right (n^(r-1)) hn₀
    rw [← pow_succ',Nat.sub_add_cancel hr] at hn₁
    have hA' : P*editDistance H T ≤ n^r := hA
    have hA'' := (Nat.mul_le_mul_right (editDistance H T) (show 4*X*B ≤ P from (Nat.mul_le_mul_right B (show 4*X ≤ 16*X by omega)).trans (Nat.le_add_right _ _))).trans hA'
    linarith only [Nat.mul_le_mul_left (4*X) hlow,hp,hn₁,hA'',Nat.mul_le_mul_left (4*X*B) hta,
      Nat.zero_le (n^r)]
  obtain ⟨b,hb,hs⟩ := exists_mem_eq_sup (range (n+1)) (nonempty_range_iff.mpr (by omega))
    (fun a => OddSets.g l a (n-a))
  have hb' : b ≤ n := by have := mem_range.mp hb; omega
  have hc : b+(n-b)=n := by omega
  have hbest : OddSets.g l b (n-b)=opt := hs.symm
  have htOpt : X*n^r ≤ X*(B*OddSets.g l b (n-b))+n^r := by
    rw [hbest]
    exact hnear.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hhOpt)) _)
  have ha' := odd_sizes (M:=M) hcard hl (hhT ▸ hnear)
  have hb'' := odd_sizes (M:=M) hc hl htOpt
  have hm := widths_near ha' hb''
  have hA'' : 2*M*editDistance H (OddSets.Parity.oddModel A l 0) ≤ n^r :=
    (Nat.mul_le_mul_right _ (show 2*M ≤ P by unfold P; omega)).trans hA
  rw [odd_part_model,show 2*l=(r-1)+1 by omega] at hA''
  have hA''' : 2*M*editDistance H (partModel A (r-1+1) (fun i => i%2=1)) ≤ n^(r-1+1) := by
    rw [Nat.sub_add_cancel hr]; rwa [Nat.sub_add_cancel hr] at hA''
  obtain ⟨A',hAcard,hfinal⟩ := resize_near (q:=r-1) M b hb' A H (fun i => i%2=1) hm hA'''
  refine ⟨A',?_,?_⟩
  · rw [hAcard,card_sdiff_of_subset (subset_univ _),card_univ,hAcard]
    exact hbest
  rw [Nat.sub_add_cancel hr] at hfinal
  simpa only [r,← odd_part_model] using hfinal

end OrdinaryStability
end


section
open Finset Turan Faces PanelMass Paint Generalized
namespace WittStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 500
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V] {H D : Graph V}
local notation "nV" => Fintype.card V

theorem guide_five (hu : Uniform D 5) (hf : WittLift.SigmaFree 5 D)
    (hn : 10^100 ≤ nV) (hh : 10^42*FiveTransfer.loadGap nV D.card ≤ nV^5) :
    ∃ s, FiveTransfer.Guide D s := by
  obtain ⟨s,hs,hv,hc⟩ := FiveGuide.improve hu (10^60)
  have hm := FiveGuide.budget hu hs rfl
  have ht := sparse_of_complete hf hc
  unfold SixGuide.score at hv
  have hd : 10^40*FiveTransfer.loadGap nV (weight D s) ≤ nV^5 := by
    unfold FiveTransfer.loadGap at *
    omega
  exact ⟨s,hs,hc,hv,FiveTransfer.small hu ht hs hn hd,FiveTransfer.large_block hu ht hs hn hd⟩

theorem guide_six (hu : Uniform D 6) (hf : WittLift.SigmaFree 6 D)
    (hn : 10^100 ≤ nV) (hh : 10^42*SixTransfer.loadGap nV D.card ≤ nV^6) :
    ∃ s, SixTransfer.Guide D s := by
  obtain ⟨s,hs,hv,hc⟩ := SixGuide.improve hu (10^60)
  have hm := SixGuide.budget hu hs rfl
  have ht := sparse_of_complete hf hc
  unfold SixGuide.score at hv
  have hd : 10^40*SixTransfer.loadGap nV (weight D s) ≤ nV^6 := by
    unfold SixTransfer.loadGap at *
    omega
  exact ⟨s,hs,hc,hv,SixTransfer.small hu ht hs hn hd,SixTransfer.large_block hu ht hs hn hd⟩

theorem charge_cleanup {n b p w T L q : ℕ} (hn : 10^100 ≤ n)
    (hW : T ≤ w+6*(n^q*p)+L)
    (h₁ : (24883200*w+n^(q+1)*p) ≤ 24883200*T+24883201*(b*n^(q+2)))
    (h₂ : b*n^(q+2) ≤ 10^78*(n^(q+1)+n^q*p+L)) :
    n^q*p ≤ L ∧ b*n^(q+2) ≤ 4*10^78*L := by
  let X := n^q*p
  let Y := b*n^(q+2)
  let Z := n^(q+1)
  change T ≤ w+6*X+L at hW
  change Y ≤ 10^78*(Z+X+L) at h₂
  have hh := Nat.mul_le_mul_right X hn
  have h₃ : 10^100*X ≤ n^(q+1)*p := by
    simpa only [X,pow_succ',mul_assoc] using hh
  have hb : Y ≤ 2*10^78*(X+L) := by
    by_cases he : b=0
    · simp [Y,he]
    have hp := Nat.mul_le_mul_right Z hn
    have hc : 10^100*Z ≤ Y := by
      apply hp.trans
      change n*n^(q+1) ≤ b*n^(q+2)
      rw [← pow_succ']
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
    omega
  have hX : X ≤ L := by omega
  exact ⟨hX,by omega⟩

theorem charge_cleanup_five {n b p w T L : ℕ} (hn : 10^100 ≤ n)
    (hW : T ≤ w+5*(n^2*p)+L)
    (h₁ : 3513840*w+n^3*p ≤ 3513840*T+3513841*(b*n^4))
    (h₂ : b*n^4 ≤ 10^78*(n^3+n^2*p+L)) :
    n^2*p ≤ L ∧ b*n^4 ≤ 4*10^78*L := by
  let X := n^2*p
  let Y := b*n^4
  change T ≤ w+5*X+L at hW
  change Y ≤ 10^78*(n^3+X+L) at h₂
  have hh := Nat.mul_le_mul_right X hn
  have h₃ : 10^100*X ≤ n^3*p := by simpa only [X,show n^3=n*n^2 by ring,mul_assoc] using hh
  have hb : Y ≤ 2*10^78*(X+L) := by
    by_cases he : b=0
    · simp [Y,he]
    have hp := Nat.mul_le_mul_right (n^3) hn
    have hc : 10^100*n^3 ≤ Y := by
      apply hp.trans
      change n*n^3 ≤ b*n^4
      rw [show n*n^3=n^4 by ring]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
    omega
  have hX : X ≤ L := by omega
  exact ⟨hX,by omega⟩

theorem sift_six {L : ℕ} (hu : Uniform H 6) (hf : WittLift.TriangleFree 6 H)
    (hn : 10^100 ≤ nV) (hL : 10^100*L ≤ nV^6)
    (he : Weights.best (Witt.design 12 Witt.W6) nV ≤ H.card+L) :
    ∃ C I : Finset V, ∃ f : V → V, ∃ G : Graph V, I.card=12 ∧ G ⊆ H ∧
      Uniform G 6 ∧ WittLift.SigmaFree 6 G ∧
      (∀ x, f x ∈ I) ∧ (∀ E ∈ G, E ⊆ C ∧ Set.InjOn f (E : Set V)) ∧
      (H \ G).card ≤ 10^80*L := by
  let n := nV
  let D := solid H 6
  let p := (SixTransfer.rare H).card
  let t := Weights.best (Witt.design 12 Witt.W6) n
  change t ≤ H.card+L at he
  change 10^100*L ≤ n^6 at hL
  have hD : Uniform D 6 := fun _ h => hu _ (solid_sub H 6 h)
  have hd := solid_free hu (by decide) hf
  have h₀ := SixRate.almost_best n
  have h₁ := SixTransfer.count_split H
  have h₂ := poor_cost (r:=6) H (by decide)
  have h₃ := Nat.mul_le_mul_right (n^5) hn
  have h₄ := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 4 ≤ 5)
  rw [show n*n^5=n^6 by ring] at h₃
  have hG : 10^42*SixTransfer.loadGap n D.card ≤ n^6 := by
    unfold SixTransfer.loadGap
    change 11*n^6 ≤ 248832*t+100000*n^4 at h₀
    change H.card=D.card+(poor H 6).card at h₁
    change (poor H 6).card ≤ 6*n^5 at h₂
    exact (Nat.mul_le_mul_left _ (show 550*n^6-12441600*D.card ≤
      10^9*n^5+12441600*L by omega)).trans (by omega)
  obtain ⟨s,g⟩ := guide_six hD hd hn hG
  have hp := SixTransfer.poor_edges H
  have hb := SixTransfer.bad_count hD hd g hn
  have hh := SixTransfer.rare_cost hu hf hn g
  let b := (SixTransfer.bad D s).card
  have hw : t ≤ D.card+6*(n^3*p)+L := by
    change 11*n^6 ≤ 248832*t+100000*n^4 at h₀
    change H.card=D.card+(poor H 6).card at h₁
    change (poor H 6).card ≤ p*(6*n^3) at hp
    linarith only [h₁,hp,he]
  have hb' : b*n^5 ≤ 10^78*(n^4+n^3*p+L) := by
    change b*n^5 ≤ 10^70*(SixTransfer.loadGap n D.card+n^4) at hb
    unfold SixTransfer.loadGap at hb
    change 11*n^6 ≤ 248832*t+100000*n^4 at h₀
    omega
  have hpay := charge_cleanup (q:=3) hn hw hh hb'
  obtain ⟨f,hf',hi⟩ := SixTransfer.partitions hu hf (solid_sub H 6) hd g
  let C := (SixTransfer.bad D s)ᶜ
  let G := Pendant.within D C
  have hsub : G ⊆ H := (filter_subset _ _).trans (solid_sub H 6)
  have hcost := SixTransfer.remove (k:=5) hD (SixTransfer.bad D s)
  refine ⟨C,SixTransfer.points s,f,G,g.design.size,hsub,fun E h => hu E (hsub h),
    SixTransfer.restrict_free hd _,hf',?_,?_⟩
  · intro E hE
    obtain ⟨hd',hC⟩ := mem_filter.mp hE
    exact ⟨hC,fun a ha c hc he => hi E (hsub hE) (mem_inter.mpr ⟨ha,hC ha⟩) (mem_inter.mpr ⟨hc,hC hc⟩) he⟩
  rw [card_sdiff_of_subset hsub]
  change D.card ≤ G.card+b*n^5 at hcost
  change H.card=D.card+(poor H 6).card at h₁
  change (poor H 6).card ≤ p*(6*n^3) at hp
  have hpay₁ : n^3*p ≤ L := hpay.1
  have hpay₂ : b*n^5 ≤ 4*10^78*L := hpay.2
  have hg : H.card ≤ G.card+10^80*L := by linarith only [hcost,h₁,hp,hpay₁,hpay₂,Nat.zero_le L]
  omega

theorem sift_five {L : ℕ} (hu : Uniform H 5) (hf : WittLift.TriangleFree 5 H)
    (hn : 10^100 ≤ nV) (hL : 10^100*L ≤ nV^5)
    (he : Weights.best (Witt.design 11 Witt.W5) nV ≤ H.card+L) :
    ∃ C I : Finset V, ∃ f : V → V, ∃ G : Graph V, I.card=11 ∧ G ⊆ H ∧
      Uniform G 5 ∧ WittLift.SigmaFree 5 G ∧
      (∀ x, f x ∈ I) ∧ (∀ E ∈ G, E ⊆ C ∧ Set.InjOn f (E : Set V)) ∧
      (H \ G).card ≤ 10^80*L := by
  let n := nV
  let D := solid H 5
  let p := (FiveTransfer.rare H).card
  let t := Weights.best (Witt.design 11 Witt.W5) n
  change t ≤ H.card+L at he
  change 10^100*L ≤ n^5 at hL
  have hD : Uniform D 5 := fun _ h => hu _ (solid_sub H 5 h)
  have hd := solid_free hu (by decide) hf
  have h₀ := FiveRate.almost_best n
  have h₁ := FiveTransfer.count_split H
  have h₂ := poor_cost (r:=5) H (by decide)
  have h₃ := Nat.mul_le_mul_right (n^4) hn
  have h₄ := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 3 ≤ 4)
  rw [show n*n^4=n^5 by ring] at h₃
  have hG : 10^42*FiveTransfer.loadGap n D.card ≤ n^5 := by
    unfold FiveTransfer.loadGap
    change 6*n^5 ≤ 14641*t+20000*n^3 at h₀
    change H.card=D.card+(poor H 5).card at h₁
    change (poor H 5).card ≤ 5*n^4 at h₂
    exact (Nat.mul_le_mul_left _ (show 720*n^5-1756920*D.card ≤
      10^9*n^4+1756920*L by omega)).trans (by omega)
  obtain ⟨s,g⟩ := guide_five hD hd hn hG
  have hp := FiveTransfer.poor_edges H
  have hb := FiveTransfer.bad_count hD hd g hn
  have hh := FiveTransfer.rare_cost hu hf hn g
  let b := (FiveTransfer.bad D s).card
  have hw : t ≤ D.card+5*(n^2*p)+L := by
    change 6*n^5 ≤ 14641*t+20000*n^3 at h₀
    change H.card=D.card+(poor H 5).card at h₁
    change (poor H 5).card ≤ p*(5*n^2) at hp
    linarith only [h₁,hp,he]
  have hb' : b*n^4 ≤ 10^78*(n^3+n^2*p+L) := by
    change b*n^4 ≤ 10^70*(FiveTransfer.loadGap n D.card+n^3) at hb
    unfold FiveTransfer.loadGap at hb
    change 6*n^5 ≤ 14641*t+20000*n^3 at h₀
    omega
  have hpay := charge_cleanup_five hn hw hh hb'
  obtain ⟨f,hf',hi⟩ := FiveTransfer.partitions hu hf (solid_sub H 5) hd g
  let C := (FiveTransfer.bad D s)ᶜ
  let G := Pendant.within D C
  have hsub : G ⊆ H := (filter_subset _ _).trans (solid_sub H 5)
  have hcost := SixTransfer.remove (k:=4) hD (FiveTransfer.bad D s)
  refine ⟨C,FiveTransfer.points s,f,G,g.design.size,hsub,fun E h => hu E (hsub h),
    FiveTransfer.restrict_free hd _,hf',?_,?_⟩
  · intro E hE
    obtain ⟨hd',hC⟩ := mem_filter.mp hE
    exact ⟨hC,fun a ha c hc he => hi E (hsub hE) (mem_inter.mpr ⟨ha,hC ha⟩) (mem_inter.mpr ⟨hc,hC hc⟩) he⟩
  rw [card_sdiff_of_subset hsub]
  change D.card ≤ G.card+b*n^4 at hcost
  change H.card=D.card+(poor H 5).card at h₁
  change (poor H 5).card ≤ p*(5*n^2) at hp
  have hpay₁ : n^2*p ≤ L := hpay.1
  have hpay₂ : b*n^4 ≤ 4*10^78*L := hpay.2
  have hg : H.card ≤ G.card+10^80*L := by linarith only [hcost,h₁,hp,hpay₁,hpay₂,Nat.zero_le L]
  omega

end WittStability
end


section
open Finset Turan Faces PanelMass
namespace WittStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 500
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V] {D : Graph V}
variable {s : V → ℕ} {a b : V} {n : ℕ}
local notation "nV" => Fintype.card V

theorem moving_subset (hb : b ∈ layer s 0) (a : V) :
    layer (move s a b) 0 ⊆ layer s 0 := by
  intro x hx
  by_cases he : x=b
  · exact he.symm ▸ hb
  have h := (mem_filter.mp hx).2
  by_cases ha : x=a
  · simp [move,ha] at h
  exact mem_filter.mpr ⟨mem_univ _,by simpa only [move,if_neg ha,if_neg he] using h⟩

theorem compress_support (D : Graph V) (s : V → ℕ) :
    ∃ t, (∑ i, t i) = (∑ i, s i) ∧ weight D s ≤ weight D t ∧
      completeOn D (layer t 0) ∧ layer t 0 ⊆ layer s 0 := by
  by_cases hh : completeOn D (layer s 0)
  · exact ⟨s,rfl,le_rfl,hh,Subset.refl _⟩
  unfold completeOn at hh
  push Not at hh
  obtain ⟨a,ha,b,hb,hn,hs⟩ := hh
  rcases le_total (∑ E ∈ D,slope s a E) (∑ E ∈ D,slope s b E) with he|he
  · obtain ⟨t,ht,hf,hx,hsub⟩ := compress_support D (move s a b)
    have h := shift s hn hs
    exact ⟨t,ht.trans (move_sum s hn),by
      linarith only [h,hf,Nat.mul_le_mul_left (s a) he],hx,hsub.trans (moving_subset hb _)⟩
  obtain ⟨t,ht,hf,hx,hsub⟩ := compress_support D (move s b a)
  have h := shift s hn.symm (reverse hs)
  exact ⟨t,ht.trans (move_sum s hn.symm),by
    linarith only [h,hf,Nat.mul_le_mul_left (s b) he],hx,hsub.trans (moving_subset ha _)⟩
termination_by size s 0
decreasing_by
  · exact smaller ha hb
  · exact smaller hb ha

theorem weighted_five (hu : Uniform D 5) (hf : WittLift.SigmaFree 5 D)
    (hs : ∑ i,s i=n) (hn : 10^50 ≤ n) : weight D s ≤ Weights.best (Witt.design 11 Witt.W5) n := by
  obtain ⟨t,ht,he,hc,_⟩ := compress_support D s
  rcases le_total (weight D t) (Weights.best (Witt.design 11 Witt.W5) n) with h|h
  · exact he.trans h
  exact he.trans_eq (FiveRate.sparse_exact hu (sparse_of_complete hf hc) (ht.trans hs) hn h).1

theorem weighted_six (hu : Uniform D 6) (hf : WittLift.SigmaFree 6 D)
    (hs : ∑ i,s i=n) (hn : 10^50 ≤ n) : weight D s ≤ Weights.best (Witt.design 12 Witt.W6) n := by
  obtain ⟨t,ht,he,hc,_⟩ := compress_support D s
  rcases le_total (weight D t) (Weights.best (Witt.design 12 Witt.W6) n) with h|h
  · exact he.trans h
  exact he.trans_eq (SixRate.sparse_exact hu (sparse_of_complete hf hc) (ht.trans hs) hn h).1

theorem panel_five (hu : Uniform D 5) (hf : WittLift.SigmaFree 5 D)
    (hV : nV=11) (hs : ∑ i,s i=n) (hn : 10^100 ≤ n)
    (he : 10^50*Weights.best (Witt.design 11 Witt.W5) n ≤ 10^50*weight D s+n^5) :
    FiveRate.Design D univ ∧ layer s 0=univ := by
  obtain ⟨t,ht,hst,hc,hsub⟩ := compress_support D s
  have hl : 10^40*FiveTransfer.loadGap n (weight D t) ≤ n^5 := by
    have hh := FiveRate.almost_best n
    have hn' := Nat.mul_le_mul_right (n^3) (show 10^100 ≤ n^2 from hn.trans
      (Nat.le_self_pow (by decide : 2≠0) _))
    rw [show n^2*n^3=n^5 by ring] at hn'
    unfold FiveTransfer.loadGap
    have ht := Nat.mul_le_mul_left (10^50) hst
    omega
  have hD := FiveTransfer.large_block hu (sparse_of_complete hf hc) (ht.trans hs) hn hl
  have hU : FiveTransfer.core t n=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,hV,hD.size]
  have hu₀ : (univ : Finset V) ⊆ layer t 0 := hU ▸ layer_mono (Nat.zero_le _)
  rw [hU] at hD
  exact ⟨by simpa only [Pendant.within,subset_univ,filter_true] using hD,
    eq_of_subset_of_card_le (subset_univ _) (card_le_card (hu₀.trans hsub))⟩

theorem panel_six (hu : Uniform D 6) (hf : WittLift.SigmaFree 6 D)
    (hV : nV=12) (hs : ∑ i,s i=n) (hn : 10^100 ≤ n)
    (he : 10^50*Weights.best (Witt.design 12 Witt.W6) n ≤ 10^50*weight D s+n^6) :
    SixRate.Design D univ ∧ layer s 0=univ := by
  obtain ⟨t,ht,hst,hc,hsub⟩ := compress_support D s
  have hl : 10^40*SixTransfer.loadGap n (weight D t) ≤ n^6 := by
    have hh := SixRate.almost_best n
    have hn' := Nat.mul_le_mul_right (n^4) (show 10^100 ≤ n^2 from hn.trans
      (Nat.le_self_pow (by decide : 2≠0) _))
    rw [show n^2*n^4=n^6 by ring] at hn'
    unfold SixTransfer.loadGap
    have ht := Nat.mul_le_mul_left (10^50) hst
    omega
  have hD := SixTransfer.large_block hu (sparse_of_complete hf hc) (ht.trans hs) hn hl
  have hU : SixTransfer.core t n=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,hV,hD.size]
  have hu₀ : (univ : Finset V) ⊆ layer t 0 := hU ▸ layer_mono (Nat.zero_le _)
  rw [hU] at hD
  exact ⟨by simpa only [Pendant.within,subset_univ,filter_true] using hD,
    eq_of_subset_of_card_le (subset_univ _) (card_le_card (hu₀.trans hsub))⟩

end WittStability
end


section
open Finset Turan Faces
namespace WittStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V] {D : Graph V}
variable {S T U : Finset V} {r j : ℕ}
local notation "nV" => Fintype.card V

theorem extensions (hu : Uniform D r) (S : Finset V) :
    (∑ x ∈ univ \ S, deg D (insert x S)) = (r-S.card)*deg D S := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm]
  have hh (E : Finset V) (hE : E ∈ D) :
      (∑ x ∈ univ \ S, if insert x S ⊆ E then 1 else 0) =
        (r-S.card)*(if S ⊆ E then 1 else 0) := by
    by_cases h : S ⊆ E
    · rw [if_pos h,mul_one,← card_filter]
      have h' : (univ \ S).filter (fun x => insert x S ⊆ E)=E \ S := by
        ext x
        simp [h,insert_subset_iff,and_comm]
      rw [h',card_sdiff_of_subset h,hu _ hE]
    rw [if_neg h,mul_zero]
    exact sum_eq_zero (fun x hx => if_neg (fun hh => h ((subset_insert _ _).trans hh)))
  rw [sum_congr rfl hh,mul_sum]

theorem restricted_incidence (D : Graph V) (S : Finset V) (j : ℕ) :
    (∑ T ∈ S.powersetCard j, deg D T) = ∑ E ∈ D, (S ∩ E).card.choose j := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun E _ => ?_)
  rw [← card_filter]
  rw [show (S.powersetCard j).filter (· ⊆ E)=(S ∩ E).powersetCard j by
    ext T
    simp only [mem_filter,mem_powersetCard,subset_inter_iff]
    tauto,card_powersetCard]

theorem lower_degree {d : ℕ} (hd : FiveRate.Design D (univ : Finset V)) (hS : S.card=j)
    (_hj : j<5) (h : ∀ T : Finset V, T.card=j+1 → deg D T=d) :
    (5-j)*deg D S=(11-j)*d := by
  have hs := extensions hd.uniform S
  have hn : nV=11 := by simpa only [card_univ] using hd.size
  have hh : ∀ x ∈ univ \ S, deg D (insert x S)=d := by
    intro x hx
    exact h _ (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,hS])
  rw [sum_congr rfl hh,sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,hn,hS] at hs
  exact hs.symm

theorem degree_three (hd : FiveRate.Design D (univ : Finset V)) (hS : S.card=3) :
    deg D S=4 := by
  have h := lower_degree hd hS (by decide) (fun S hs => hd.full S (subset_univ _) hs)
  omega

theorem degree_two (hd : FiveRate.Design D (univ : Finset V)) (hS : S.card=2) :
    deg D S=12 := by
  have h := lower_degree hd hS (by decide) (fun S hs => degree_three hd hs)
  omega

theorem degree_one (hd : FiveRate.Design D (univ : Finset V)) (hS : S.card=1) :
    deg D S=30 := by
  have h := lower_degree hd hS (by decide) (fun S hs => degree_two hd hs)
  omega

theorem degree_zero (hd : FiveRate.Design D (univ : Finset V)) :
    D.card=66 := by
  have h := lower_degree (S:=∅) hd (by simp : (∅ : Finset V).card=0)
    (by decide) (fun S hs => degree_one hd hs)
  simpa [deg] using (show deg D (∅ : Finset V)=66 by omega)

private theorem alternating : ∀ j : Fin 6,
    (if j.val=0 then 1 else 0)+j.val.choose 1+j.val.choose 3+j.val.choose 5 =
      1+j.val.choose 2+j.val.choose 4 := by decide +kernel

theorem disjoint_blocks (hd : FiveRate.Design D (univ : Finset V)) (hS : S.card=5) :
    (D.filter (Disjoint S)).card+(if S ∈ D then 1 else 0)=1 := by
  have eq₀ (E : Finset V) : (S ∩ E).card=0 ↔ Disjoint S E := by
    simp [Finset.disjoint_iff_inter_eq_empty]
  have eq₅ (E : Finset V) (he : E ∈ D) :
      (S ∩ E).card.choose 5=(if E=S then 1 else 0) := by
    have hc := card_le_card (inter_subset_left : S ∩ E ⊆ S)
    have hE := hd.uniform _ he
    by_cases h : E=S
    · simp [h,hS]
    have hh : (S ∩ E).card<5 := by
      by_contra! hn
      have ht : S ∩ E = S := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact h (eq_of_subset_of_card_le (inter_eq_left.mp ht) (by omega)).symm
    rw [if_neg h,Nat.choose_eq_zero_of_lt hh]
  have hi (E : Finset V) (he : E ∈ D) :
      (if Disjoint S E then 1 else 0)+(S ∩ E).card.choose 1+
        (S ∩ E).card.choose 3+(if E=S then 1 else 0) =
        1+(S ∩ E).card.choose 2+(S ∩ E).card.choose 4 := by
    simp only [← eq₀,← eq₅ E he]
    exact alternating ⟨(S ∩ E).card,by have := card_le_card (inter_subset_left : S ∩ E ⊆ S); omega⟩
  have hh (k d : ℕ) (h : ∀ T : Finset V, T.card=k → deg D T=d) :
      (∑ E ∈ D, (S ∩ E).card.choose k)=(5:ℕ).choose k*d := by
    rw [← restricted_incidence]
    rw [sum_congr rfl (fun T ht => h T (mem_powersetCard.mp ht).2),sum_const,
      smul_eq_mul,card_powersetCard,hS]
  have hmain := sum_congr (s₁:=D) rfl hi
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at hmain
  have heq : (D.filter (·=S)).card=(if S ∈ D then 1 else 0) := by
    by_cases hs : S ∈ D
    · rw [if_pos hs,show D.filter (·=S)={S} by ext E; simp only [mem_filter,mem_singleton]; exact ⟨And.right,fun h => ⟨h.symm ▸ hs,h⟩⟩]
      simp
    rw [if_neg hs,show D.filter (·=S)=∅ by ext E; simp only [mem_filter,notMem_empty,iff_false]; exact fun h => hs (h.2 ▸ h.1)]
    simp
  rw [heq,hh 1 30 (fun _ => degree_one hd),hh 2 12 (fun _ => degree_two hd),
    hh 3 4 (fun _ => degree_three hd),hh 4 1 (fun T => hd.full T (subset_univ _)),
    degree_zero hd] at hmain
  rw [show (5:ℕ).choose 1=5 by decide,show (5:ℕ).choose 2=10 by decide,
    show (5:ℕ).choose 3=10 by decide,show (5:ℕ).choose 4=5 by decide] at hmain
  change (D.filter (Disjoint S)).card+5*30+10*4+(if S ∈ D then 1 else 0)=66+10*12+5*1 at hmain
  omega

end WittStability
end


section
open Finset Turan Faces
namespace WittStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V] {D : Graph V}
variable {S T U : Finset V} {r j : ℕ}
local notation "nV" => Fintype.card V

theorem degree_unique {G : Graph V} {P E : Finset V} (he : E ∈ G) (hp : P ⊆ E)
    (h : ∀ F ∈ G, P ⊆ F → F=E) : deg G P=1 := by
  unfold deg
  rw [show G.filter (P ⊆ ·)={E} by
    ext F
    simp only [mem_filter,mem_singleton]
    exact ⟨fun hf => h F hf.1 hf.2,fun heq => heq.symm ▸ ⟨he,hp⟩⟩,card_singleton]

theorem unique_edge_of_degree {G : Graph V} {P : Finset V} (h : deg G P=1) :
    ∃ E ∈ G, P ⊆ E ∧ ∀ F ∈ G, P ⊆ F → F=E := by
  unfold deg at h
  obtain ⟨E,hE⟩ := card_eq_one.mp h
  obtain ⟨he,hp⟩ := mem_filter.mp (show E ∈ G.filter (P ⊆ ·) from hE ▸ mem_singleton_self _)
  exact ⟨E,he,hp,fun F hf hh => mem_singleton.mp (hE ▸ mem_filter.mpr ⟨hf,hh⟩)⟩

def someEmbed (V : Type) : V ↪ Option V := ⟨some,Option.some_injective _⟩
local notation "ι" => someEmbed V

def oldPoints (X : Finset (Option V)) : Finset V := univ.filter (fun x => some x ∈ X)

theorem map_some_iff {x : V} {E : Finset V} : some x ∈ E.map ι ↔ x ∈ E := by
  change ι x ∈ E.map ι ↔ x ∈ E
  exact mem_map' _

theorem none_not_map (E : Finset V) : none ∉ E.map ι := by
  intro h
  obtain ⟨x,hx,h⟩ := mem_map.mp h
  exact Option.some_ne_none _ h

theorem old_with_none {X : Finset (Option V)} (hx : none ∈ X) :
    insert none ((oldPoints X).map ι)=X := by
  ext x
  cases x with
  | none => simp [hx]
  | some x =>
    rw [mem_insert,or_iff_right (Option.some_ne_none _),map_some_iff]
    simp [oldPoints]

theorem old_without_none {X : Finset (Option V)} (hx : none ∉ X) :
    (oldPoints X).map ι=X := by
  ext x
  cases x with
  | none => exact iff_of_false (none_not_map _) hx
  | some x =>
    rw [map_some_iff]
    simp [oldPoints]

theorem old_insert_iff {X : Finset (Option V)} {E : Finset V} :
    X ⊆ insert none (E.map ι) ↔ oldPoints X ⊆ E := by
  constructor
  · intro h x hx
    exact map_some_iff.mp ((mem_insert.mp (h ((mem_filter.mp hx).2))).resolve_left (Option.some_ne_none _))
  intro h x hx
  cases x with
  | none => exact mem_insert_self _ _
  | some x => exact mem_insert_of_mem (map_some_iff.mpr (h (mem_filter.mpr ⟨mem_univ _,hx⟩)))

theorem old_complement_iff {X : Finset (Option V)} {E : Finset V} (hX : none ∉ X) :
    X ⊆ (univ \ E).map ι ↔ Disjoint (oldPoints X) E := by
  nth_rw 1 [← old_without_none hX]
  rw [Finset.map_subset_map,Finset.subset_sdiff]
  simp

def extendFive (D : Graph V) : Graph (Option V) :=
  (D.image (fun E => insert none (E.map ι))) ∪ (D.image (fun E => (univ \ E).map ι))

theorem extend_design (hd : FiveRate.Design D (univ : Finset V)) :
    SixRate.Design (extendFive D) univ := by
  have hV : nV=11 := by simpa only [card_univ] using hd.size
  constructor
  · simp [Fintype.card_option,hV]
  · intro E he
    rcases mem_union.mp he with h|h <;> obtain ⟨F,hF,rfl⟩ := mem_image.mp h
    · rw [card_insert_of_notMem (none_not_map F),card_map,hd.uniform _ hF]
    rw [card_map,card_sdiff_of_subset (subset_univ _),card_univ,hV,hd.uniform _ hF]
  · exact fun _ _ => subset_univ _
  intro X _ hX
  let T := oldPoints X
  by_cases hx : none ∈ X
  · have ht : T.card=4 := by
      rw [← old_with_none hx,card_insert_of_notMem (none_not_map T),card_map] at hX
      omega
    obtain ⟨E,he,hE,huniq⟩ := unique_edge_of_degree (hd.full T (subset_univ _) ht)
    refine degree_unique (E:=insert none (E.map ι)) (mem_union_left _ (mem_image.mpr ⟨E,he,rfl⟩))
      (old_insert_iff.mpr hE) ?_
    intro F hf h
    rcases mem_union.mp hf with hf|hf <;> obtain ⟨A,hA,rfl⟩ := mem_image.mp hf
    · rw [huniq _ hA (old_insert_iff.mp h)]
    exact (none_not_map _ (h hx)).elim
  have ht : T.card=5 := by rw [← old_without_none hx,card_map] at hX; exact hX
  have hD := disjoint_blocks hd ht
  by_cases he : T ∈ D
  · rw [if_pos he] at hD
    refine degree_unique (E:=insert none (T.map ι)) (mem_union_left _ (mem_image.mpr ⟨T,he,rfl⟩))
      (old_insert_iff.mpr (Subset.refl _)) ?_
    intro F hf h
    rcases mem_union.mp hf with hf|hf <;> obtain ⟨A,hA,rfl⟩ := mem_image.mp hf
    · have ha : T=A := eq_of_subset_of_card_le (old_insert_iff.mp h) (by rw [ht,hd.uniform _ hA])
      rw [ha]
    have ha := mem_filter.mpr ⟨hA,(old_complement_iff hx).mp h⟩
    have := card_pos.mpr (show (D.filter (Disjoint T)).Nonempty from ⟨A,ha⟩)
    omega
  rw [if_neg he,add_zero] at hD
  obtain ⟨E,hE⟩ := card_eq_one.mp hD
  obtain ⟨he',hdis⟩ := mem_filter.mp (show E ∈ D.filter (Disjoint T) from hE ▸ mem_singleton_self _)
  refine degree_unique (E:=(univ \ E).map ι) (mem_union_right _ (mem_image.mpr ⟨E,he',rfl⟩))
    ((old_complement_iff hx).mpr hdis) ?_
  intro F hf h
  rcases mem_union.mp hf with hf|hf <;> obtain ⟨A,hA,rfl⟩ := mem_image.mp hf
  · have ha : T=A := eq_of_subset_of_card_le (old_insert_iff.mp h) (by rw [ht,hd.uniform _ hA])
    exact (he (ha.symm ▸ hA)).elim
  have h' : A ∈ D.filter (Disjoint T) := mem_filter.mpr ⟨hA,(old_complement_iff hx).mp h⟩
  have hi : A=E := mem_singleton.mp (show A ∈ ({E} : Finset (Finset V)) from hE ▸ h')
  rw [hi]

end WittStability
end


section
open Finset Turan Faces SixRate DesignIso
namespace WittStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {V : Type} [Fintype V] [DecidableEq V] {D : Graph V}
variable {U : Finset V} {v : V}
local notation "W₅" => Witt.design 11 Witt.W5
local notation "W₆" => Witt.design 12 Witt.W6

theorem frame_point (hd : SixRate.Design D U) (hv : v ∈ U) :
    ∃ B p, DesignIso.Frame D U B p ∧ p 0=v := by
  obtain ⟨B,p,h⟩ := DesignIso.frame_exists hd
  obtain ⟨C,hC,hvc⟩ : ∃ C ∈ D, v ∈ U \ C := by
    by_cases H : v ∈ B
    · refine ⟨U \ B,SixGuide.mirror hd h.block,mem_sdiff.mpr ⟨hv,?_⟩⟩
      exact fun h' => (mem_sdiff.mp h').2 H
    exact ⟨B,h.block,mem_sdiff.mpr ⟨hv,H⟩⟩
  have hc : (U \ C).card=6 := by
    rw [card_sdiff_of_subset (hd.inside _ hC),hd.size,hd.uniform _ hC]
  let e : Pt ≃ ↥(U \ C) := (Fintype.equivFinOfCardEq ((Fintype.card_coe (U \ C)).trans hc)).symm
  let g := (Equiv.swap (0:Pt) (e.symm ⟨v,hvc⟩)).trans e
  refine ⟨C,fun i => (g i).val,⟨hd,hC,fun _ _ h => g.injective (Subtype.ext h),?_⟩,?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (g i).property
    intro hx
    exact mem_image.mpr ⟨g.symm ⟨x,hx⟩,mem_univ _,by simp⟩
  simp [g]

theorem pointed_witt (hd : SixRate.Design D U) (hv : v ∈ U) :
    ∃ f : V → Fin 12, U.image f=univ ∧ Set.InjOn f (U : Set V) ∧ f v=Fin.last 11 ∧
      ∀ E ∈ D, E.image f ∈ W₆ := by
  obtain ⟨B,p,h,hv'⟩ := frame_point hd hv
  obtain ⟨B',q,h',hq⟩ := frame_point SixRate.witt (mem_univ (Fin.last 11))
  obtain ⟨g,hg⟩ := correspond h h'
  refine ⟨g,hg.onto,hg.inject,?_,fun E he => hg.preserves he⟩
  rw [← hv',hg.point,hq]

private def attachLast (E : Finset (Fin 11)) : Finset (Fin 12) :=
  insert (Fin.last 11) (E.image Fin.castSucc)

theorem derive_five :
    (W₆).filter (Fin.last 11 ∈ ·) = (W₅).image attachLast := by
  decide +kernel

theorem five_labelled (hd : FiveRate.Design D (univ : Finset V)) :
    ∃ f : V → Fin 11, Function.Bijective f ∧ D.image (fun E => E.image f)=W₅ := by
  obtain ⟨g,hg,hi,hnone,hEdge⟩ := pointed_witt (extend_design hd) (mem_univ (none : Option V))
  have hne (x : V) : (g (some x)).val<11 := by
    have hn : g (some x) ≠ Fin.last 11 := by
      intro h
      rw [← hnone] at h
      have hh := hi (mem_univ (some x)) (mem_univ none) h
      exact Option.some_ne_none _ hh
    have hlt := (g (some x)).isLt
    by_contra! h
    exact hn (Fin.ext (by simp; omega))
  let f (x : V) : Fin 11 := ⟨(g (some x)).val,hne x⟩
  have hf (x : V) : Fin.castSucc (f x)=g (some x) := rfl
  have fi : Function.Injective f := by
    intro x y h
    exact Option.some_injective _ (hi (mem_univ (some x)) (mem_univ (some y)) (by
      rw [← hf x,← hf y,h]))
  have hV : Fintype.card V=11 := by simpa only [card_univ] using hd.size
  have fs : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fi,by simp [hV]⟩
  refine ⟨f,fs,eq_of_subset_of_card_le ?_ ?_⟩
  · intro X hX
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hX
    have hx := hEdge _ (show insert none (E.map (someEmbed V)) ∈ extendFive D from
      mem_union_left _ (mem_image.mpr ⟨E,hE,rfl⟩))
    have hEq : (insert none (E.map (someEmbed V))).image g=attachLast (E.image f) := by
      rw [image_insert,hnone,attachLast,Finset.map_eq_image,image_image,image_image]
      rfl
    rw [hEq] at hx
    have ht : attachLast (E.image f) ∈ (W₆).filter (Fin.last 11 ∈ ·) :=
      mem_filter.mpr ⟨hx,mem_insert_self _ _⟩
    rw [derive_five] at ht
    obtain ⟨B,hB,hEq⟩ := mem_image.mp ht
    have h' : B.image Fin.castSucc=(E.image f).image Fin.castSucc := by
      apply_fun (fun S : Finset (Fin 12) => S.erase (Fin.last 11)) at hEq
      have no (S : Finset (Fin 11)) : Fin.last 11 ∉ S.image Fin.castSucc := by
        rintro h
        obtain ⟨i,_,hi⟩ := mem_image.mp h
        have := i.isLt
        have hv := congrArg Fin.val hi
        change i.val=11 at hv
        omega
      simpa only [attachLast,erase_insert (no B),erase_insert (no (E.image f))] using hEq
    have hfin := Finset.image_injective (Fin.castSucc_injective 11) h'
    exact hfin ▸ hB
  rw [card_image_of_injective _ (Finset.image_injective fi),degree_zero hd,Witt.design5.1]

end WittStability
end


section
open Finset Turan Faces
namespace PanelSampling
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
variable {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]

def mix (S : Finset I) (a b : ((i : I) → Z i)) : ((i : I) → Z i) :=
  fun i => if i ∈ S then b i else a i

theorem fixed_count (S : Finset I) (fixed : ((i : I) → Z i)) :
    ((univ : Finset ((i : I) → Z i)).filter (fun f => ∀ i ∈ S, f i=fixed i)).card *
      (∏ i ∈ S, Fintype.card (Z i)) = Fintype.card ((i : I) → Z i) := by
  classical
  let Q := (univ : Finset ((i : I) → Z i)).filter (fun f => ∀ i ∈ S, f i=fixed i)
  let e : ((i : I) → Z i) ≃ ((i : S) → Z i.val) × Q :=
    ⟨fun h => ⟨fun i => h i.val,⟨mix S h fixed,mem_filter.mpr
        ⟨mem_univ _,fun i hi => if_pos hi⟩⟩⟩,
      fun p i => if h : i ∈ S then p.1 ⟨i,h⟩ else p.2.val i,
      by intro h; funext i; by_cases hi : i ∈ S <;> simp [hi,mix],
      by
        rintro ⟨p,g⟩
        apply Prod.ext
        · funext i
          simp [i.property]
        · apply Subtype.ext
          funext i
          by_cases hi : i ∈ S
          · exact (if_pos hi).trans (((mem_filter.mp g.property).2 i hi).symm)
          · simp [hi,mix]⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_pi,Fintype.card_coe,Finset.univ_eq_attach] at h
  have hh : (∏ i ∈ S.attach, Fintype.card (Z i.val)) = ∏ i ∈ S, Fintype.card (Z i) :=
    prod_attach S (fun i => Fintype.card (Z i))
  rw [hh] at h
  rw [Fintype.card_pi]
  exact (mul_comm _ _).trans h.symm

theorem mix_count (S : Finset I) (Good : ((i : I) → Z i) → Prop) [DecidablePred Good] :
    ((univ : Finset (((i : I) → Z i) × ((i : I) → Z i))).filter (fun p => ¬ Good (mix S p.1 p.2))).card =
      ((univ : Finset ((i : I) → Z i)).filter (fun p => ¬ Good p)).card*Fintype.card ((i : I) → Z i) := by
  classical
  let T : Finset (((i : I) → Z i) × ((i : I) → Z i)) := (univ : Finset ((i : I) → Z i)).filter (fun p => ¬ Good p) ×ˢ univ
  have ht : T.card=((univ : Finset ((i : I) → Z i)).filter (fun p => ¬ Good p)).card*Fintype.card ((i : I) → Z i) := by
    simp [T]
  rw [← ht]
  refine card_bij' (fun p _ => (mix S p.1 p.2,mix S p.2 p.1))
    (fun p _ => (mix S p.1 p.2,mix S p.2 p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,mem_univ _⟩
  · intro p hp
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h : mix S (mix S p.1 p.2) (mix S p.2 p.1)=p.1 := by
      funext i
      by_cases hi : i ∈ S <;> simp [mix,hi]
    rw [h]
    exact (mem_filter.mp (mem_product.mp hp).1).2
  all_goals
    intro p hp
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [mix,hi]

variable {B : Type} [DecidableEq B]

def broken (S : Finset I) (Good : ((i : I) → Z i) → Prop) [DecidablePred Good] (f : ((i : I) → Z i) → B) :
    Finset (((i : I) → Z i) × ((i : I) → Z i)) :=
  (univ : Finset (((i : I) → Z i) × ((i : I) → Z i))).filter (fun p =>
    ¬ Good p.1 ∨ ¬ Good (mix S p.1 p.2) ∨ f p.1 ≠ f (mix S p.1 p.2))

theorem broken_count (Good : ((i : I) → Z i) → Prop) [DecidablePred Good] (f : ((i : I) → Z i) → B)
    (hc : ∀ (a b : ((i : I) → Z i)) (i : I), (∀ j ≠ i, a j=b j) → Good a → Good b → f a=f b)
    (S : Finset I) :
    (broken S Good f).card ≤ (S.card+1)*
      ((univ : Finset ((i : I) → Z i)).filter (fun p => ¬ Good p)).card * Fintype.card ((i : I) → Z i) := by
  induction S using Finset.induction_on with
  | empty =>
    have h₀ (a b : ((i : I) → Z i)) : mix ∅ a b=a := by funext i; simp [mix]
    simp only [broken,h₀,ne_eq,not_true_eq_false,or_false,or_self,card_empty,zero_add,one_mul]
    rw [← mix_count ∅ Good]
    simp only [h₀]
    exact le_rfl
  | insert i S hi ih =>
    let C := (univ : Finset (((i : I) → Z i) × ((i : I) → Z i))).filter (fun p => ¬ Good (mix (insert i S) p.1 p.2))
    have hsub : broken (insert i S) Good f ⊆ broken S Good f ∪ C := by
      intro p hp
      by_contra! hn
      have h₀ := not_or.mp (show ¬ (p ∈ broken S Good f ∨ p ∈ C) by simpa only [mem_union] using hn)
      have h' : Good p.1 ∧ Good (mix S p.1 p.2) ∧ f p.1=f (mix S p.1 p.2) := by
        have h := h₀.1
        simp [broken] at h
        exact h
      have h'' : Good (mix (insert i S) p.1 p.2) := by simpa [C] using h₀.2
      have eq := hc (mix S p.1 p.2) (mix (insert i S) p.1 p.2) i
        (by intro j hj; simp [mix,hj]) h'.2.1 h''
      have hp' := (mem_filter.mp hp).2
      simp [h'.1,h'',h'.2.2.trans eq] at hp'
    have hu := (card_le_card hsub).trans (card_union_le ..)
    unfold C at hu
    rw [mix_count] at hu
    rw [card_insert_of_notMem hi]
    calc
      _ ≤ _ := hu
      _ ≤ _ := Nat.add_le_add_right ih _
      _ = _ := by ring

theorem near_constant (Good : ((i : I) → Z i) → Prop) [DecidablePred Good] (f : ((i : I) → Z i) → B)
    [Nonempty ((i : I) → Z i)]
    (hc : ∀ (a b : ((i : I) → Z i)) (i : I), (∀ j ≠ i, a j=b j) → Good a → Good b → f a=f b)
    (he : (Fintype.card I+1)*((univ : Finset ((i : I) → Z i)).filter (fun p => ¬ Good p)).card < Fintype.card ((i : I) → Z i)) :
    ∃ a : ((i : I) → Z i), Good a ∧
      ((univ : Finset ((i : I) → Z i)).filter (fun b => f a ≠ f b)).card ≤
        (Fintype.card I+1)*((univ : Finset ((i : I) → Z i)).filter (fun p => ¬ Good p)).card := by
  let bound := (Fintype.card I+1)*((univ : Finset ((i : I) → Z i)).filter (fun p => ¬ Good p)).card
  let D (a : ((i : I) → Z i)) := (univ : Finset ((i : I) → Z i)).filter (fun b => ¬ Good a ∨ ¬ Good b ∨ f a ≠ f b)
  have hh := broken_count Good f hc (univ : Finset I)
  have h₀ (a b : ((i : I) → Z i)) : mix univ a b=b := by funext i; simp [mix]
  have ht : (broken (univ : Finset I) Good f).card=∑ a, (D a).card := by
    rw [← card_sigma]
    refine card_bij' (fun p _ => ⟨p.1,p.2⟩) (fun p _ => (p.1,p.2)) ?_ ?_
      (by intros; rfl) (by intros; rfl)
    · intro p hp
      simpa only [broken,mem_filter,mem_univ,true_and,h₀,mem_sigma,D] using hp
    · intro p hp
      simpa only [broken,mem_filter,mem_univ,true_and,h₀,mem_sigma,D] using hp
  have ha : ∃ a : ((i : I) → Z i), (D a).card ≤ bound := by
    by_contra! he
    have hp : (univ : Finset ((i : I) → Z i)).Nonempty := univ_nonempty
    have h' := sum_lt_sum_of_nonempty hp (fun a _ => he a)
    rw [sum_const,smul_eq_mul,card_univ] at h'
    rw [ht,card_univ] at hh
    change (∑ a, (D a).card) ≤ bound*Fintype.card ((i : I) → Z i) at hh
    linarith only [h',hh]
  obtain ⟨a,ha⟩ := ha
  have hg : Good a := by
    by_contra! h
    have h' : D a=univ := by ext; simp [D,h]
    simp only [h',card_univ] at ha
    exact (not_le_of_gt he) ha
  refine ⟨a,hg,(card_le_card (fun b hb => mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr (mem_filter.mp hb).2)⟩ : _ ⊆ D a)).trans ha⟩

end PanelSampling
end


section
open Finset Turan Faces PanelMass
namespace PanelSampling
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {r : ℕ}

def fiber (c : V → I) (i : I) : Finset V := univ.filter (fun x => c x=i)
def active (c : V → I) : Finset I := univ.filter (fun i => (fiber c i).Nonempty)
def width (c : V → I) (i : I) := (fiber c i).card

def options (c : V → I) (v : V) (i : I) : Finset V :=
  if i ∈ active c then fiber c i else {v}

abbrev Picks (c : V → I) (v : V) := ∀ i, ↥(options c v i)

def read {c : V → I} {v : V} (p : Picks c v) (i : I) : V := (p i).val

theorem reads {c : V → I} {v : V} (p : Picks c v) {i : I} (hi : i ∈ active c) :
    c (read p i)=i := by
  have h : read p i ∈ options c v i := (p i).property
  rw [options,if_pos hi] at h
  exact (mem_filter.mp h).2

theorem nonempty_options (c : V → I) (v : V) (i : I) : (options c v i).Nonempty := by
  by_cases hi : i ∈ active c
  · rw [options,if_pos hi]
    exact (mem_filter.mp hi).2
  rw [options,if_neg hi]
  exact singleton_nonempty _

instance (c : V → I) (v : V) : Nonempty (Picks c v) :=
  ⟨fun i => Classical.choice ((nonempty_coe_sort).mpr (nonempty_options c v i))⟩

theorem width_sum (c : V → I) : ∑ i, width c i=Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=c) (fun _ _ => mem_univ _)
  simpa only [width,fiber,card_univ] using h.symm

theorem images_active (c : V → I) (E : Finset V) : E.image c ⊆ active c := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

def liftGraph (c : V → I) (r : ℕ) (P : Finset V → Prop) [DecidablePred P] : Graph V :=
  (allSets V r).filter fun E => Set.InjOn c (E : Set V) ∧ P E

theorem in_lift {c : V → I} {P : Finset V → Prop} [DecidablePred P] {E : Finset V} :
    E ∈ liftGraph c r P ↔ E.card=r ∧ Set.InjOn c (E : Set V) ∧ P E := by
  simp only [liftGraph,mem_filter,all_mem]

def scan {c : V → I} {v : V} (p : Picks c v) (r : ℕ) (P : Finset V → Prop)
    [DecidablePred P] : Graph I :=
  (allSets I r).filter fun E => E ⊆ active c ∧ P (E.image (read p))

theorem in_scan {c : V → I} {v : V} {p : Picks c v} {P : Finset V → Prop}
    [DecidablePred P] {E : Finset I} :
    E ∈ scan p r P ↔ E.card=r ∧ E ⊆ active c ∧ P (E.image (read p)) := by
  simp only [scan,mem_filter,all_mem]

theorem read_inj {c : V → I} {v : V} (p : Picks c v) {E : Finset I} (he : E ⊆ active c) :
    Set.InjOn (read p) (E : Set I) := fun i hi j hj h => by
  rw [← reads p (he hi),← reads p (he hj),h]

theorem scan_image {c : V → I} {v : V} (p : Picks c v) {E : Finset I} (he : E ⊆ active c) :
    (E.image (read p)).image c=E := by
  rw [image_image]
  rw [show E.image (c ∘ read p)=E.image id from image_congr (fun i hi => reads p (he hi)),image_id]

abbrev selected {c : V → I} {v : V} (p : Picks c v) (E : Finset V) :=
  ∀ x ∈ E, read p (c x)=x

theorem selected_image {c : V → I} {v : V} {p : Picks c v} {E : Finset V}
    (h : selected p E) : (E.image c).image (read p)=E := by
  rw [image_image]
  exact (image_congr h).trans image_id

theorem score_sample {c : V → I} {v : V} (p : Picks c v) (r : ℕ)
    (P : Finset V → Prop) [DecidablePred P] :
    weight (scan p r P) (width c) =
      ∑ E ∈ liftGraph c r P, if selected p E then ∏ i ∈ E.image c, width c i else 0 := by
  classical
  let T := (liftGraph c r P).filter (selected p)
  have hscan : scan p r P = T.image (fun E => E.image c) := by
    ext E
    rw [in_scan,mem_image]
    constructor
    · rintro ⟨hc,ha,hp⟩
      let X := E.image (read p)
      have hX : X.card=r := (card_image_of_injOn (read_inj p ha)).trans hc
      have hC : Set.InjOn c (X : Set V) := by
        intro x hx y hy h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        apply congrArg (read p)
        simpa only [reads p (ha hi),reads p (ha hj)] using h
      have hsel : selected p X := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        rw [reads p (ha hi)]
      exact ⟨X,mem_filter.mpr ⟨in_lift.mpr ⟨hX,hC,hp⟩,hsel⟩,scan_image p ha⟩
    rintro ⟨X,hX,rfl⟩
    obtain ⟨ha,hsel⟩ := mem_filter.mp hX
    obtain ⟨hc,hinj,hp⟩ := in_lift.mp ha
    rw [card_image_of_injOn hinj,selected_image hsel]
    exact ⟨hc,images_active c X,hp⟩
  have hi : Set.InjOn (fun E : Finset V => E.image c) (T : Set (Finset V)) := by
    intro E hE F hF he
    change E.image c=F.image c at he
    rw [← selected_image (mem_filter.mp hE).2,← selected_image (mem_filter.mp hF).2,he]
  rw [weight,hscan,sum_image hi]
  rw [sum_filter]

theorem choice_for_edge {c : V → I} {v : V} {E : Finset V}
    (h : Set.InjOn c (E : Set V)) : ∃ p : Picks c v, selected p E := by
  classical
  let p₀ : Picks c v := Classical.choice inferInstance
  have h₁ (i : I) (hi : i ∈ E.image c) : ∃ y ∈ E, c y=i := mem_image.mp hi
  let p (i : I) : ↥(options c v i) := if hi : i ∈ E.image c then
    ⟨(h₁ i hi).choose,by
      rw [options,if_pos (images_active c E hi)]
      exact mem_filter.mpr ⟨mem_univ _,(h₁ i hi).choose_spec.2⟩⟩ else p₀ i
  refine ⟨p,?_⟩
  intro x hx
  let hi := mem_image_of_mem c hx
  change (p (c x)).val=x
  simp only [p,dif_pos hi]
  exact h ((h₁ (c x) hi).choose_spec.1) hx ((h₁ (c x) hi).choose_spec.2)

theorem sample_count {c : V → I} {v : V} {E : Finset V}
    (h : Set.InjOn c (E : Set V)) :
    ((univ : Finset (Picks c v)).filter (fun p => selected p E)).card *
      (∏ i ∈ E.image c, width c i) = Fintype.card (Picks c v) := by
  classical
  obtain ⟨f,hf⟩ := choice_for_edge (v:=v) h
  have he : ((univ : Finset (Picks c v)).filter (fun p => selected p E)) =
      univ.filter (fun p => ∀ i ∈ E.image c, p i=f i) := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro hp i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact Subtype.ext ((hp x hx).trans (hf x hx).symm)
    intro hp x hx
    exact (congrArg Subtype.val (hp (c x) (mem_image_of_mem _ hx))).trans (hf x hx)
  rw [he,← fixed_count (E.image c) f]
  congr 1
  exact prod_congr rfl (fun i hi => by rw [Fintype.card_coe,options,if_pos (images_active c E hi),width])

theorem score_average (c : V → I) (v : V) (r : ℕ)
    (P : Finset V → Prop) [DecidablePred P] :
    (∑ p : Picks c v, weight (scan p r P) (width c)) =
      Fintype.card (Picks c v)*(liftGraph c r P).card := by
  classical
  simp_rw [score_sample]
  rw [sum_comm]
  have he (E : Finset V) (hE : E ∈ liftGraph c r P) :
      (∑ p : Picks c v, if selected p E then ∏ i ∈ E.image c, width c i else 0) =
        Fintype.card (Picks c v) := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact sample_count (in_lift.mp hE).2.1
  rw [sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]

end PanelSampling
end


section
open Finset Turan Faces PanelMass OrdinaryStability
namespace PanelSampling
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {G H : Graph V} {F D : Graph I} {r : ℕ}

theorem unique_in_panel {G : Graph V} {P : Finset V} (h : deg G P=1) :
    ∃ E ∈ G, P ⊆ E ∧ ∀ F ∈ G, P ⊆ F → F=E := by
  unfold deg at h
  obtain ⟨E,hE⟩ := card_eq_one.mp h
  obtain ⟨he,hp⟩ := mem_filter.mp (show E ∈ G.filter (P ⊆ ·) from hE ▸ mem_singleton_self _)
  exact ⟨E,he,hp,fun F hf hh => mem_singleton.mp (hE ▸ mem_filter.mpr ⟨hf,hh⟩)⟩


def exactDesign (G : Graph I) (r : ℕ) :=
  Uniform G r ∧ ∀ X : Finset I, X.card=r-1 → deg G X=1

theorem exact_away (_hr : 1 ≤ r) (hg : exactDesign F r) (hh : exactDesign D r) (i : I)
    (he : ∀ E : Finset I, i ∉ E → (E ∈ F ↔ E ∈ D)) : F=D := by
  have aux (F D : Graph I) (hg : exactDesign F r) (hh : exactDesign D r)
      (he : ∀ E : Finset I, i ∉ E → (E ∈ F ↔ E ∈ D)) : F ⊆ D := by
    intro E hE
    by_cases hi : i ∈ E
    · let X := E.erase i
      have hc : X.card=r-1 := by rw [card_erase_of_mem hi,hg.1 _ hE]
      obtain ⟨T,hT,hXT,huniq⟩ := unique_in_panel (hh.2 X hc)
      by_cases hit : i ∈ T
      · have heq : E=T := eq_of_subset_of_card_le (by
          rw [← insert_erase hi]
          exact insert_subset hit hXT) (by rw [hg.1 _ hE,hh.1 _ hT])
        rwa [heq]
      have htF := (he T hit).mpr hT
      obtain ⟨R,hR,hXR,huniq⟩ := unique_in_panel (hg.2 X hc)
      have h₁ := huniq E hE (erase_subset _ _)
      have h₂ := huniq T htF hXT
      rw [h₂.symm] at h₁
      exact (hit (h₁ ▸ hi)).elim
    exact (he E hi).mp hE
  exact Subset.antisymm (aux F D hg hh he) (aux D F hh hg (fun E hE => (he E hE).symm))

theorem scan_away {c : V → I} {v : V} {P : Finset V → Prop} [DecidablePred P]
    {a b : Picks c v} (i : I) (h : ∀ j ≠ i, a j=b j) (hr : 1 ≤ r)
    (ha : exactDesign (scan a r P) r) (hb : exactDesign (scan b r P) r) :
    scan a r P=scan b r P := by
  apply exact_away hr ha hb i
  intro E hi
  have h' : E.image (read a)=E.image (read b) :=
    image_congr (fun j hj => congrArg Subtype.val (h j (fun he => hi (he ▸ hj))))
  simp only [in_scan,h']

theorem scan_sigma {c : V → I} {v : V} (p : Picks c v)
    (h : WittLift.SigmaFree r G) : WittLift.SigmaFree r (scan p r (· ∈ G)) := by
  intro X hc a b ha hb hn ha' hb' E hE h₁ h₂
  have hXa := (in_scan.mp ha').2.1
  have hXb := (in_scan.mp hb').2.1
  have hx : X ⊆ active c := (subset_insert _ _).trans hXa
  have haa := hXa (mem_insert_self _ _)
  have hbb := hXb (mem_insert_self _ _)
  have h₀ : (X.image (read p)).card=r-1 := (card_image_of_injOn (read_inj p hx)).trans hc
  have hab (a : I) (haa : a ∈ active c) (h : a ∉ X) : read p a ∉ X.image (read p) := by
    intro h'
    obtain ⟨x,hx',he⟩ := mem_image.mp h'
    have := congrArg c he
    rw [reads p (hx hx'),reads p haa] at this
    exact h (this ▸ hx')
  have hab' : read p a ≠ read p b := by
    intro h'
    exact hn (by simpa only [reads p haa,reads p hbb] using congrArg c h')
  have hA := (in_scan.mp ha').2.2
  have hB := (in_scan.mp hb').2.2
  rw [image_insert] at hA hB
  exact h _ h₀ _ _ (hab _ haa ha) (hab _ hbb hb) hab' hA hB _
    (in_scan.mp hE).2.2 (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂)

theorem lift_eq (c : V → I) (hu : Uniform G r)
    (h : ∀ E ∈ G, Set.InjOn c (E : Set V)) : liftGraph c r (· ∈ G)=G := by
  ext E
  exact ⟨fun h => (in_lift.mp h).2.2,fun he => in_lift.mpr ⟨hu E he,h E he,he⟩⟩

def blowup (c : V → I) (r : ℕ) (F : Graph I) : Graph V :=
  liftGraph c r (fun E => E.image c ∈ F)

theorem blowup_iff (c : V → I) {E : Finset V} :
    E ∈ blowup c r F ↔ E.card=r ∧ Set.InjOn c (E : Set V) ∧ E.image c ∈ F := in_lift

theorem mismatch_average {c : V → I} {v : V} (hu : Uniform G r) (hF : Uniform F r)
    (h : ∀ E ∈ G, Set.InjOn c (E : Set V)) (ha : active c=univ) :
    (∑ p : Picks c v,
        weight ((scan p r (· ∈ G) \ F) ∪ (F \ scan p r (· ∈ G))) (width c)) =
      Fintype.card (Picks c v)*editDistance G (blowup c r F) := by
  classical
  let P (E : Finset V) := (E ∈ G ∧ E.image c ∉ F) ∨ (E ∉ G ∧ E.image c ∈ F)
  have h₁ (p : Picks c v) :
      scan p r P = (scan p r (· ∈ G) \ F) ∪ (F \ scan p r (· ∈ G)) := by
    ext X
    unfold P
    have hX : X ⊆ active c := by simpa only [ha] using (subset_univ X)
    simp only [in_scan,ha,subset_univ,true_and,mem_union,mem_sdiff,scan_image p hX]
    by_cases he : X ∈ F
    · have hx := hF X he
      simp [he,hx]
    simp [he]
  have h₂ : liftGraph c r P = (G \ blowup c r F) ∪ (blowup c r F \ G) := by
    ext E
    unfold P
    simp only [in_lift,blowup_iff,mem_sdiff,mem_union]
    by_cases he : E ∈ G
    · simp [he,hu E he,h E he]
    simp [he]
  have hh := score_average c v r P
  simp_rw [h₁] at hh
  rw [h₂,card_union_of_disjoint (disjoint_left.mpr (by
    intro E hE hE'
    exact (mem_sdiff.mp hE).2 (mem_sdiff.mp hE').1))] at hh
  exact hh

theorem scan_weight_le {c : V → I} (h : Uniform F r) :
    weight F (width c) ≤ (Fintype.card V)^r := by
  exact total_weight h (width_sum c)

theorem recover {c : V → I} (v : V) {T K : ℕ} (hr : 1 ≤ r)
    (hu : Uniform G r) (h : ∀ E ∈ G, Set.InjOn c (E : Set V))
    (cap : ∀ p : Picks c v, weight (scan p r (· ∈ G)) (width c) ≤ T)
    (recognize : ∀ p : Picks c v, K*T ≤ K*weight (scan p r (· ∈ G)) (width c)+(Fintype.card V)^r →
      exactDesign (scan p r (· ∈ G)) r ∧ active c=univ)
    (density : (Fintype.card I+1)*K*(T-G.card) < (Fintype.card V)^r) :
    ∃ F : Graph I, exactDesign F r ∧ editDistance G (blowup c r F) ≤
      (Fintype.card I+1)*K*(T-G.card) := by
  classical
  let n := Fintype.card V
  let P := Fintype.card (Picks c v)
  let f (p : Picks c v) := scan p r (· ∈ G)
  let Good (p : Picks c v) := exactDesign (f p) r ∧ active c=univ
  let Bad := (univ : Finset (Picks c v)).filter (fun p => ¬ Good p)
  have hP : 0 < P := Fintype.card_pos
  have he := score_average c v r (· ∈ G)
  rw [lift_eq c hu h] at he
  change (∑ p, weight (f p) (width c)) = P*G.card at he
  have hT := sum_le_sum (s:=univ) (fun p _ => cap p)
  rw [sum_const,smul_eq_mul] at hT
  change (∑ p, weight (f p) (width c)) ≤ P*T at hT
  have hTG : G.card ≤ T := Nat.le_of_mul_le_mul_left (he ▸ hT) hP
  have he' : ∑ p, (T-weight (f p) (width c))=P*(T-G.card) := by
    have hh := sum_congr (s₁:=univ) rfl
      (fun p _ => Nat.sub_add_cancel (cap p))
    rw [sum_add_distrib,sum_const,smul_eq_mul,he] at hh
    change (∑ p, (T-weight (f p) (width c))) + P*G.card=P*T at hh
    rw [Nat.mul_sub]
    omega
  have hbad (p : Picks c v) (hp : p ∈ Bad) :
      n^r ≤ K*(T-weight (f p) (width c)) := by
    have hn := (mem_filter.mp hp).2
    by_contra! h'
    have hp' := Nat.sub_add_cancel (cap p)
    exact hn (recognize p (by linarith only [h'.le,congrArg (K*·) hp']))
  have hz := (sum_le_sum hbad).trans (sum_le_sum_of_subset (subset_univ Bad))
  rw [sum_const,smul_eq_mul,← mul_sum,he'] at hz
  have hcnt : (Fintype.card I+1)*Bad.card < P := by
    by_contra! not
    have h₁ := Nat.mul_le_mul_right (n^r) not
    have h₂ := Nat.mul_le_mul_left (Fintype.card I+1) hz
    have h₃ := Nat.mul_lt_mul_of_pos_right density hP
    change (Fintype.card I+1)*K*(T-G.card)*P < n^r*P at h₃
    linarith only [h₁,h₂,h₃]
  obtain ⟨a,ha,hac⟩ := near_constant Good f
    (fun a b i he ha hb => scan_away i he hr ha.1 hb.1) hcnt
  let err (p : Picks c v) := (f p \ f a) ∪ (f a \ f p)
  have hz' := mismatch_average (c:=c) (v:=v) hu ha.1.1 h ha.2
  change (∑ p, weight (err p) (width c))=P*editDistance G (blowup c r (f a)) at hz'
  have hp (p : Picks c v) :
      weight (err p) (width c) ≤ if f a ≠ f p then n^r else 0 := by
    split
    · apply scan_weight_le
      intro E hE
      rcases mem_union.mp hE with ha|ha
      · exact (in_scan.mp (mem_sdiff.mp ha).1).1
      exact (in_scan.mp (mem_sdiff.mp ha).1).1
    rename_i hn
    have hh : err p=∅ := by simp [err,not_not.mp hn]
    simp [hh,weight]
  have hs := sum_le_sum (s:=univ) (fun p _ => hp p)
  rw [hz',← sum_filter,sum_const,smul_eq_mul] at hs
  refine ⟨f a,ha.1,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hP
  have hh := Nat.mul_le_mul_right (n^r) hac
  change ((univ : Finset (Picks c v)).filter (fun b => f a ≠ f b)).card*n^r ≤
    (Fintype.card I+1)*Bad.card*n^r at hh
  have heq : (Fintype.card I+1)*(K*(P*(T-G.card))) = P*((Fintype.card I+1)*K*(T-G.card)) := by ring
  exact hs.trans (hh.trans (by simpa only [← mul_assoc,heq] using (Nat.mul_le_mul_left (Fintype.card I+1) hz).trans_eq heq))

end PanelSampling
end


section
open Finset Turan Faces PanelMass OrdinaryStability PanelSampling
namespace WittStability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 500
set_option maxHeartbeats 2100000
variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J] {G H : Graph V} {r k : ℕ}
local notation "W₅" => Witt.design 11 Witt.W5
local notation "W₆" => Witt.design 12 Witt.W6
local notation "nV" => Fintype.card V

theorem relabel_blowup (c : V → I) (g : I → J) (hi : Function.Injective g) (D : Graph I) :
    blowup c r D=blowup (g ∘ c) r (D.image (fun E => E.image g)) := by
  ext E
  simp only [blowup_iff]
  constructor
  · rintro ⟨he,hc,hd⟩
    refine ⟨he,fun x hx y hy hxy => hc hx hy (hi hxy),?_⟩
    rw [← image_image]
    exact mem_image_of_mem _ hd
  rintro ⟨he,hc,hd⟩
  refine ⟨he,fun x hx y hy hxy => hc hx hy (congrArg g hxy),?_⟩
  rw [← image_image] at hd
  obtain ⟨F,hF,h⟩ := mem_image.mp hd
  exact (Finset.image_injective hi h) ▸ hF

theorem label_restrict {I : Finset V} (f : V → V) (hf : ∀ x, f x ∈ I) (hi : I.card=k)
    (h : ∀ E ∈ G, Set.InjOn f (E : Set V)) :
    ∃ c : V → Fin k, ∀ E ∈ G, Set.InjOn c (E : Set V) := by
  let g := Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hi)
  exact ⟨fun x => g ⟨f x,hf x⟩,fun E hE x hx y hy he => h E hE hx hy (congrArg Subtype.val (g.injective he))⟩

theorem edit_of_sub {G H : Graph V} (h : G ⊆ H) (L : Graph V) :
    editDistance H L ≤ (H \ G).card+editDistance G L := by
  apply (edit_triangle H G L).trans
  simp [editDistance,sdiff_eq_empty_iff_subset.mpr h]

theorem blowup_uniform (c : V → I) (F : Graph I) : Uniform (blowup c r F) r :=
  fun _ h => (blowup_iff c |>.mp h).1

theorem edit_cap (hu : Uniform H r) (hF : Uniform G r) :
    editDistance H G ≤ 2*nV^r := by
  have hh : H ⊆ allSets V r := fun E he => all_mem.mpr (hu _ he)
  have hg : G ⊆ allSets V r := fun E he => all_mem.mpr (hF _ he)
  have h₁ := (card_le_card (sdiff_subset.trans hh : H \ G ⊆ _)).trans_eq (all_count V r)
  have h₂ := (card_le_card (sdiff_subset.trans hg : G \ H ⊆ _)).trans_eq (all_count V r)
  unfold editDistance
  linarith only [h₁,h₂,Nat.choose_le_pow nV r]

theorem five_linear (hu : Uniform H 5) (hf : WittLift.TriangleFree 5 H)
    (hn : 10^100 ≤ nV) :
    ∃ c : V → Fin 11, H.card ≤ Weights.best W₅ nV ∧
      editDistance H (blowup c 5 W₅) ≤ 10^151*(Weights.best W₅ nV-H.card) := by
  let T := Weights.best W₅ nV
  let L := T-H.card
  have hupp : H.card ≤ T := by
    by_contra! h
    exact h.not_ge (FiveRate.upper_sigma hu (FiveTransfer.transfer hu hf hn h.le) (by omega))
  have he : T ≤ H.card+L := by unfold L; omega
  by_cases hd : 10^150*L < nV^5
  · have hL : 10^100*L ≤ nV^5 := by omega
    obtain ⟨C,I,f,G,hI,hG,huG,hfree,hf',hi,hcost⟩ := sift_five hu hf hn hL he
    obtain ⟨c,hc⟩ := label_restrict f hf' hI (fun E he => (hi E he).2)
    haveI : Nonempty V := Fintype.card_pos_iff.mp (show 0<nV by omega)
    let v : V := Classical.choice inferInstance
    have hLg : T-G.card ≤ (10^80+1)*L := by
      rw [card_sdiff_of_subset hG] at hcost
      have := card_le_card hG
      omega
    have hfin : (Fintype.card (Fin 11)+1)*10^50*(T-G.card) < nV^5 := by
      rw [Fintype.card_fin]
      linarith only [Nat.mul_le_mul_left (12*10^50) hLg,hd,Nat.zero_le L]
    obtain ⟨F,hF,hE⟩ := recover v (K:=10^50) (by decide : 1 ≤ 5) huG hc
      (fun p => weighted_five (fun E he => (in_scan.mp he).1) (scan_sigma p hfree) (width_sum c) (by omega))
      (fun p hp => by
        obtain ⟨hP,hz⟩ := panel_five (fun E he => (in_scan.mp he).1) (scan_sigma p hfree)
          (Fintype.card_fin 11) (width_sum c) hn hp
        exact ⟨⟨hP.uniform,fun E hE => hP.full E (subset_univ _) hE⟩,by
          ext i
          have hi : i ∈ layer (width c) 0 := by rw [hz]; exact mem_univ _
          simp only [mem_univ,iff_true,active,mem_filter,true_and,← card_pos]
          exact (mem_filter.mp hi).2⟩) hfin
    obtain ⟨g,hg,hmodel⟩ := five_labelled (V:=Fin 11)
      ⟨by simp,hF.1,fun _ _ => subset_univ _,fun E _ hE => hF.2 E hE⟩
    refine ⟨g ∘ c,hupp,?_⟩
    have hRel : blowup c 5 F=blowup (g ∘ c) 5 W₅ := by
      simpa only [hmodel] using (relabel_blowup (r:=5) c g hg.injective F)
    rw [← hRel]
    change editDistance H (blowup c 5 F) ≤ 10^151*L
    have hdist := edit_of_sub hG (blowup c 5 F)
    change editDistance G (blowup c 5 F) ≤ 12*10^50*(T-G.card) at hE
    linarith only [hdist,hcost,hE,Nat.mul_le_mul_left (12*10^50) hLg,Nat.zero_le L]
  let c : V → Fin 11 := fun _ => 0
  refine ⟨c,hupp,?_⟩
  have hdist := edit_cap hu (blowup_uniform (r:=5) c W₅)
  change editDistance H (blowup c 5 W₅) ≤ 10^151*L
  omega

theorem six_linear (hu : Uniform H 6) (hf : WittLift.TriangleFree 6 H)
    (hn : 10^100 ≤ nV) :
    ∃ c : V → Fin 12, H.card ≤ Weights.best W₆ nV ∧
      editDistance H (blowup c 6 W₆) ≤ 10^151*(Weights.best W₆ nV-H.card) := by
  let T := Weights.best W₆ nV
  let L := T-H.card
  have hupp : H.card ≤ T := by
    by_contra! h
    exact h.not_ge (SixRate.upper_sigma hu (SixTransfer.transfer hu hf hn
      (show SixGuide.Near H from by unfold SixGuide.Near; omega)) (by omega))
  have he : T ≤ H.card+L := by unfold L; omega
  by_cases hd : 10^150*L < nV^6
  · have hL : 10^100*L ≤ nV^6 := by omega
    obtain ⟨C,I,f,G,hI,hG,huG,hfree,hf',hi,hcost⟩ := sift_six hu hf hn hL he
    obtain ⟨c,hc⟩ := label_restrict f hf' hI (fun E he => (hi E he).2)
    have hp : 0<nV := by omega
    haveI : Nonempty V := Fintype.card_pos_iff.mp hp
    let v : V := Classical.choice inferInstance
    have hLg : T-G.card ≤ (10^80+1)*L := by
      rw [card_sdiff_of_subset hG] at hcost
      have := card_le_card hG
      omega
    have hfin : (Fintype.card (Fin 12)+1)*10^50*(T-G.card) < nV^6 := by
      rw [Fintype.card_fin]
      linarith only [Nat.mul_le_mul_left (13*10^50) hLg,hd,Nat.zero_le L]
    obtain ⟨F,hF,hE⟩ := recover v (K:=10^50) (by decide : 1 ≤ 6) huG hc
      (fun p => weighted_six (fun E he => (in_scan.mp he).1) (scan_sigma p hfree) (width_sum c) (by omega))
      (fun p hp => by
        obtain ⟨hP,hz⟩ := panel_six (fun E he => (in_scan.mp he).1) (scan_sigma p hfree)
          (Fintype.card_fin 12) (width_sum c) hn hp
        exact ⟨⟨hP.uniform,fun E hE => hP.full E (subset_univ _) hE⟩,by
          ext i
          have hi : i ∈ layer (width c) 0 := by rw [hz]; exact mem_univ _
          simp only [mem_univ,iff_true,active,mem_filter,true_and,← card_pos]
          exact (mem_filter.mp hi).2⟩) hfin
    obtain ⟨g,hg,hinj,hmodel⟩ := DesignIso.witt_labelling (V:=Fin 12)
      ⟨by simp,hF.1,fun _ _ => subset_univ _,fun E _ hE => hF.2 E hE⟩
    have hi : Function.Injective g := fun x y => hinj (mem_univ x) (mem_univ y)
    have hmodel' : F.image (fun E => E.image g)=W₆ := by
      ext E
      constructor
      · intro he
        obtain ⟨B,hB,rfl⟩ := mem_image.mp he
        exact (hmodel B (subset_univ _)).mp hB
      intro hE
      let e : Fin 12 ≃ Fin 12 := Equiv.ofBijective g
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
      let X := E.image e.symm
      have hx : X.image g=E := by
        rw [image_image]
        exact (image_congr (fun i _ => e.apply_symm_apply i)).trans image_id
      exact mem_image.mpr ⟨X,(hmodel X (subset_univ _)).mpr (hx.symm ▸ hE),hx⟩
    refine ⟨g ∘ c,hupp,?_⟩
    have hRel : blowup c 6 F=blowup (g ∘ c) 6 W₆ := by
      simpa only [hmodel'] using (relabel_blowup (r:=6) c g hi F)
    rw [← hRel]
    change editDistance H (blowup c 6 F) ≤ 10^151*L
    have hdist := edit_of_sub hG (blowup c 6 F)
    change editDistance G (blowup c 6 F) ≤ 13*10^50*(T-G.card) at hE
    linarith only [hdist,hcost,hE,Nat.mul_le_mul_left (13*10^50) hLg,Nat.zero_le L]
  let c : V → Fin 12 := fun _ => 0
  refine ⟨c,hupp,?_⟩
  have hdist := edit_cap hu (blowup_uniform (r:=6) c W₆)
  change editDistance H (blowup c 6 W₆) ≤ 10^151*L
  omega


theorem five_stability (hu : Uniform H 5) (hf : WittLift.TriangleFree 5 H)
    (hn : 10^100 ≤ nV) :
    ∃ c : V → Fin 11, 10^151*H.card+editDistance H (blowup c 5 W₅) ≤ 10^151*Weights.best W₅ nV := by
  obtain ⟨c,hcard,he⟩ := five_linear hu hf hn
  refine ⟨c,?_⟩
  rw [Nat.mul_sub] at he
  omega

theorem six_stability (hu : Uniform H 6) (hf : WittLift.TriangleFree 6 H)
    (hn : 10^100 ≤ nV) :
    ∃ c : V → Fin 12, 10^151*H.card+editDistance H (blowup c 6 W₆) ≤ 10^151*Weights.best W₆ nV := by
  obtain ⟨c,hcard,he⟩ := six_linear hu hf hn
  refine ⟨c,?_⟩
  rw [Nat.mul_sub] at he
  omega

end WittStability
end

#check OrdinaryStability.odd_full_stability
#check WittStability.five_labelled
#check WittStability.five_stability
#check WittStability.six_stability

#print axioms OrdinaryStability.descending_error
#print axioms OrdinaryStability.binomial_pair
#print axioms OrdinaryStability.odd_power_difference
#print axioms OrdinaryStability.odd_polynomial_bound
#print axioms OrdinaryStability.odd_part_model
#print axioms OrdinaryStability.odd_sizes
#print axioms OrdinaryStability.odd_full_stability
#print axioms WittStability.guide_five
#print axioms WittStability.guide_six
#print axioms WittStability.charge_cleanup
#print axioms WittStability.charge_cleanup_five
#print axioms WittStability.sift_six
#print axioms WittStability.sift_five
#print axioms WittStability.moving_subset
#print axioms WittStability.compress_support
#print axioms WittStability.weighted_five
#print axioms WittStability.weighted_six
#print axioms WittStability.panel_five
#print axioms WittStability.panel_six
#print axioms WittStability.extensions
#print axioms WittStability.restricted_incidence
#print axioms WittStability.lower_degree
#print axioms WittStability.degree_three
#print axioms WittStability.degree_two
#print axioms WittStability.degree_one
#print axioms WittStability.degree_zero
#print axioms WittStability.alternating
#print axioms WittStability.disjoint_blocks
#print axioms WittStability.degree_unique
#print axioms WittStability.unique_edge_of_degree
#print axioms WittStability.map_some_iff
#print axioms WittStability.none_not_map
#print axioms WittStability.old_with_none
#print axioms WittStability.old_without_none
#print axioms WittStability.old_insert_iff
#print axioms WittStability.old_complement_iff
#print axioms WittStability.extend_design
#print axioms WittStability.frame_point
#print axioms WittStability.pointed_witt
#print axioms WittStability.derive_five
#print axioms WittStability.five_labelled
#print axioms PanelSampling.fixed_count
#print axioms PanelSampling.mix_count
#print axioms PanelSampling.broken_count
#print axioms PanelSampling.near_constant
#print axioms PanelSampling.reads
#print axioms PanelSampling.nonempty_options
#print axioms PanelSampling.width_sum
#print axioms PanelSampling.images_active
#print axioms PanelSampling.in_lift
#print axioms PanelSampling.in_scan
#print axioms PanelSampling.read_inj
#print axioms PanelSampling.scan_image
#print axioms PanelSampling.selected_image
#print axioms PanelSampling.score_sample
#print axioms PanelSampling.choice_for_edge
#print axioms PanelSampling.sample_count
#print axioms PanelSampling.score_average
#print axioms PanelSampling.unique_in_panel
#print axioms PanelSampling.exact_away
#print axioms PanelSampling.scan_away
#print axioms PanelSampling.scan_sigma
#print axioms PanelSampling.lift_eq
#print axioms PanelSampling.blowup_iff
#print axioms PanelSampling.mismatch_average
#print axioms PanelSampling.scan_weight_le
#print axioms PanelSampling.recover
#print axioms WittStability.relabel_blowup
#print axioms WittStability.label_restrict
#print axioms WittStability.edit_of_sub
#print axioms WittStability.blowup_uniform
#print axioms WittStability.edit_cap
#print axioms WittStability.five_linear
#print axioms WittStability.six_linear
#print axioms WittStability.five_stability
#print axioms WittStability.six_stability
