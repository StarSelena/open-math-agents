import OMAStatements.S_mo_109191
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.GDelta
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace MO109191Proof

open OMA.S_mo_109191 Filter Set TopologicalSpace Cardinal

private abbrev CantorSpace := ℕ → Bool

private theorem continuous_fin_section {n : ℕ} (i : Fin n) :
    Continuous (fun x : CantorSpace => (i, x)) :=
  continuous_const.prodMk continuous_id

private def C : Set (Set CantorSpace) :=
  {s | s.Finite ∨ sᶜ.Countable}

private def D : Set CantorSpace :=
  {f | ∀ᶠ n in atTop, f n = false}

private theorem cantor_uncountable : Uncountable CantorSpace := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp hc
  let g : CantorSpace := fun n => !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hnn := congr_fun hn n
  dsimp [g] at hnn
  cases hfn : f n n <;> simp [hfn] at hnn

private theorem aleph0_lt_mk_cantor : ℵ₀ < #CantorSpace :=
  @Cardinal.aleph0_lt_mk CantorSpace cantor_uncountable

private theorem D_countable : D.Countable := by
  have hsub : D = ⋃ N : ℕ, {f : CantorSpace | ∀ n, N ≤ n → f n = false} := by
    ext f
    simp [D, eventually_atTop]
  rw [hsub]
  refine countable_iUnion fun N => ?_
  let r : {f : CantorSpace | ∀ n, N ≤ n → f n = false} → (Fin N → Bool) :=
    fun f i => f.1 i.1
  have hr : Function.Injective r := by
    intro a b hab
    ext n
    by_cases hn : n < N
    · exact congr_fun hab ⟨n, hn⟩
    · have hle : N ≤ n := Nat.le_of_not_lt hn
      exact (a.2 n hle).trans (b.2 n hle).symm
  exact hr.countable

private theorem D_infinite : D.Infinite := by
  refine infinite_of_injective_forall_mem
    (f := fun n : ℕ => fun k : ℕ => decide (k = n)) ?_ ?_
  · intro m n hmn
    have h := congr_fun hmn m
    simpa using h
  · intro n
    refine eventually_atTop.mpr ⟨n + 1, fun k hk => ?_⟩
    exact decide_eq_false (Nat.ne_of_gt hk)

private theorem D_equiv_nat : Nonempty (D ≃ ℕ) := by
  have : Countable D := D_countable.to_subtype
  have : Infinite D := D_infinite.to_subtype
  exact Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 D).trans Cardinal.mk_nat.symm)

private theorem D_dense : Dense D := by
  refine dense_iff_inter_open.mpr fun U hU hne => ?_
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU x hx
  let y : CantorSpace := fun n => if n ∈ I then x n else false
  refine ⟨y, hIU fun i hi => ?_, eventually_atTop.mpr ⟨I.sup id + 1, fun n hn => ?_⟩⟩
  · dsimp [y]
    rw [if_pos (Finset.mem_coe.mp hi)]
    exact (hu i (Finset.mem_coe.mp hi)).2
  · have hnot : n ∉ I := fun hin => by
      have hle : n ≤ I.sup id := Finset.le_sup (f := id) hin
      omega
    dsimp [y]
    exact if_neg hnot

private theorem D_compl_mk : #((Dᶜ : Set CantorSpace)) = #CantorSpace := by
  refine le_antisymm (mk_subtype_le _) ?_
  let inj : CantorSpace → (Dᶜ : Set CantorSpace) :=
    fun f => ⟨fun k => if k % 2 = 0 then true else f (k / 2), fun hf => by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hf
      have h0 := hN (2 * N) (by omega)
      have hm : (2 * N) % 2 = 0 := by omega
      dsimp only at h0
      rw [if_pos hm] at h0
      exact Bool.noConfusion h0⟩
  have hinj : Function.Injective inj := by
    intro f g hfg
    ext n
    have h := congr_fun (congr_arg Subtype.val hfg) (2 * n + 1)
    have hm : (2 * n + 1) % 2 ≠ 0 := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    simpa [inj, hm, hd] using h
  exact mk_le_of_injective hinj

private theorem D_compl_equiv_cantor : Nonempty ((Dᶜ : Set CantorSpace) ≃ CantorSpace) :=
  Cardinal.eq.mp D_compl_mk

private theorem D_not_isGδ : ¬ IsGδ D := by
  intro hG
  have hnowhere : ∀ x : CantorSpace, IsNowhereDense ({x} : Set CantorSpace) := by
    intro x
    rw [IsClosed.isNowhereDense_iff isClosed_singleton]
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp isOpen_interior z hz
    have hsub : (I : Set ℕ).pi u ⊆ ({x} : Set CantorSpace) := hIU.trans interior_subset
    let M := I.sup id + 1
    let y : CantorSpace := fun n => if n ∈ I then z n else !(x n)
    have hy : y ∈ (I : Set ℕ).pi u := fun i hi => by
      dsimp [y]
      rw [if_pos (Finset.mem_coe.mp hi)]
      exact (hu i (Finset.mem_coe.mp hi)).2
    have hyx : y = x := hsub hy
    have hnot : M ∉ I := fun hM => by
      have hle : M ≤ I.sup id := Finset.le_sup (f := id) hM
      omega
    have hM := congr_fun hyx M
    dsimp [y] at hM
    rw [if_neg hnot] at hM
    cases hxM : x M <;> simp [hxM] at hM
  have hmeagre : IsMeagre D := by
    have hD : D = ⋃ x ∈ D, ({x} : Set CantorSpace) := by simp
    rw [hD]
    exact isMeagre_biUnion D_countable fun x _ => (hnowhere x).isMeagre
  exact not_isMeagre_of_isGδ_of_dense hG D_dense hmeagre

private theorem D_not_mem_C : D ∉ C := by
  rintro (hfin | hcnt)
  · exact D_infinite hfin
  · have hcc : Uncountable (Dᶜ : Set CantorSpace) := by
      have hlt : ℵ₀ < #((Dᶜ : Set CantorSpace)) := by
        rw [D_compl_mk]
        exact aleph0_lt_mk_cantor
      exact Cardinal.aleph0_lt_mk_iff.mp hlt
    exact hcc.not_countable hcnt.to_subtype

private theorem not_realizable_C : ¬ Realizable C := by
  rintro ⟨t, ht⟩
  let _ := t
  have : Uncountable CantorSpace := cantor_uncountable
  have hsingle_open : ∀ x : CantorSpace, @IsOpen CantorSpace t {x} := by
    intro x
    have hxC : ({x} : Set CantorSpace) ∈ C := Or.inl (finite_singleton x)
    have hxG : @IsGδ CantorSpace t {x} := (ht {x}).mp hxC
    obtain ⟨U, hUopen, hxU⟩ := (@isGδ_iff_eq_iInter_nat CantorSpace t {x}).mp hxG
    have hnot_all : ¬ ∀ n : ℕ, (U n)ᶜ.Countable := by
      intro hall
      have hxc : ({x}ᶜ : Set CantorSpace).Countable := by
        have heq : ({x} : Set CantorSpace)ᶜ = ⋃ n : ℕ, (U n)ᶜ := by
          rw [hxU, compl_iInter]
        rw [heq]
        exact countable_iUnion hall
      have hxunc : Uncountable ({x}ᶜ : Set CantorSpace) := by
        rw [← not_countable_iff]
        intro hc
        have huniv : (Set.univ : Set CantorSpace).Countable := by
          have : (Set.univ : Set CantorSpace) = ({x} : Set CantorSpace) ∪ {x}ᶜ := by simp
          rw [this]
          exact (countable_singleton x).union hc
        exact cantor_uncountable.not_countable (countable_univ_iff.mp huniv)
      exact hxunc.not_countable hxc.to_subtype
    obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, ¬ (U n)ᶜ.Countable := by
      by_contra h
      apply hnot_all
      intro n
      by_contra hn
      exact h ⟨n, hn⟩
    have hU0_mem : U n₀ ∈ C := (ht (U n₀)).mpr (hUopen n₀).isGδ
    have hU0_fin : (U n₀).Finite := by
      rcases hU0_mem with hf | hc
      · exact hf
      · exact False.elim (hn₀ hc)
    let bad : Set CantorSpace := U n₀ \ {x}
    have hbad_fin : bad.Finite := hU0_fin.sdiff
    let S : Finset CantorSpace := hbad_fin.toFinset
    have hsep : ∀ y : CantorSpace, ∃ n : ℕ, y ∈ S → y ∉ U n := by
      intro y
      by_cases hy : y ∈ S
      · have hy' : y ∈ U n₀ \ {x} := hbad_fin.mem_toFinset.mp hy
        have hyne : y ≠ x := hy'.2
        have hex : ∃ n : ℕ, y ∉ U n := by
          by_contra h
          have hyall : ∀ n, y ∈ U n := fun n => by
            by_contra hyn
            exact h ⟨n, hyn⟩
          have hyx : y ∈ ({x} : Set CantorSpace) := by
            rw [hxU]
            exact mem_iInter.mpr hyall
          exact hyne hyx
        obtain ⟨n, hn⟩ := hex
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => False.elim (hy h)⟩
    choose fn hfn using hsep
    have heq : ({x} : Set CantorSpace) = U n₀ ∩ ⋂ y ∈ S, U (fn y) := by
      ext z
      constructor
      · intro hz
        rw [hxU] at hz
        refine ⟨mem_iInter.mp hz n₀, mem_biInter fun y _ => mem_iInter.mp hz (fn y)⟩
      · rintro ⟨hz0, hzi⟩
        by_contra hzx
        have hzS : z ∈ S := hbad_fin.mem_toFinset.mpr ⟨hz0, hzx⟩
        exact hfn z hzS (mem_iInter₂.mp hzi z hzS)
    rw [heq]
    exact (hUopen n₀).inter (isOpen_biInter_finset fun y _ => hUopen (fn y))
  have hD_open : @IsOpen CantorSpace t D := by
    have hD : D = ⋃ x ∈ D, ({x} : Set CantorSpace) := by simp
    rw [hD]
    exact isOpen_biUnion fun x _ => hsingle_open x
  have hD_C : D ∈ C := (ht D).mpr hD_open.isGδ
  exact D_not_mem_C hD_C

private theorem C_subset_of_polish {t : TopologicalSpace CantorSpace}
    (ht : @PolishSpace CantorSpace t) : C ⊆ {s | @IsGδ CantorSpace t s} := by
  let _ := t
  have : @PolishSpace CantorSpace t := ht
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable CantorSpace
  intro s hs
  change @IsGδ CantorSpace t s
  rcases hs with hfin | hcnt
  · exact hfin.isGδ
  · simpa only [compl_compl] using hcnt.isGδ_compl

private theorem not_isGδ_of_compl_lt_mk {t : TopologicalSpace CantorSpace}
    (ht : @PolishSpace CantorSpace t) {s : Set CantorSpace}
    (hunc : ¬ sᶜ.Countable) (hlt : #((sᶜ : Set CantorSpace)) < #CantorSpace) :
    ¬ @IsGδ CantorSpace t s := by
  let _ := t
  have : @PolishSpace CantorSpace t := ht
  intro hsG
  obtain ⟨U, hUopen, hsU⟩ := (@isGδ_iff_eq_iInter_nat CantorSpace t s).mp hsG
  have hex : ∃ n : ℕ, ¬ (U n)ᶜ.Countable := by
    by_contra hall
    apply hunc
    have hsc : sᶜ = ⋃ n : ℕ, (U n)ᶜ := by rw [hsU, compl_iInter]
    rw [hsc]
    refine countable_iUnion fun n => ?_
    by_contra hc
    exact hall ⟨n, hc⟩
  obtain ⟨n, hn⟩ := hex
  have hclosed : @IsClosed CantorSpace t (U n)ᶜ := (hUopen n).isClosed_compl
  obtain ⟨f, hfrange, _, hinj⟩ :=
    IsClosed.exists_nat_bool_injection_of_not_countable hclosed hn
  have hsub : (U n)ᶜ ⊆ sᶜ := by
    rw [hsU, compl_iInter]
    exact subset_iUnion (fun m => (U m)ᶜ) n
  let g : CantorSpace → (sᶜ : Set CantorSpace) := fun x => ⟨f x, hsub (hfrange ⟨x, rfl⟩)⟩
  have hginj : Function.Injective g := fun a b hab => hinj (congr_arg Subtype.val hab)
  have hle : #CantorSpace ≤ #((sᶜ : Set CantorSpace)) := mk_le_of_injective hginj
  exact (not_lt_of_ge hle) hlt

private theorem exists_in_finite_cover_infinite {α : Type*} {P : Finset α}
    {S : Set CantorSpace} {f : α → Set CantorSpace}
    (hcov : S ⊆ ⋃ p ∈ P, f p) (hinf : S.Infinite) :
    ∃ p ∈ P, (S ∩ f p).Infinite := by
  by_contra h
  have hfin : (⋃ p ∈ P, S ∩ f p).Finite :=
    P.finite_toSet.biUnion fun p hp => by
      by_contra hi
      exact h ⟨p, hp, hi⟩
  have hsub : S ⊆ ⋃ p ∈ P, S ∩ f p := by
    intro x hx
    obtain ⟨p, hp, hfx⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨p, hp, hx, hfx⟩
  exact hinf (hfin.subset hsub)

private theorem exists_in_finite_cover_mk_eq {α : Type*} {P : Finset α}
    {S : Set CantorSpace} {f : α → Set CantorSpace}
    (hcov : S ⊆ ⋃ p ∈ P, f p) (hmk : #S = #CantorSpace) :
    ∃ p ∈ P, #((S ∩ f p : Set CantorSpace)) = #CantorSpace := by
  classical
  by_contra h
  have hlt : ∀ p ∈ P, #((S ∩ f p : Set CantorSpace)) < #CantorSpace := by
    intro p hp
    refine lt_of_le_of_ne (mk_subtype_le _) ?_
    intro heq
    exact h ⟨p, hp, heq⟩
  have hlt_union : ∀ (Q : Finset α),
      (∀ p ∈ Q, #((S ∩ f p : Set CantorSpace)) < #CantorSpace) →
      #((⋃ p ∈ Q, S ∩ f p : Set CantorSpace)) < #CantorSpace := by
    intro Q
    refine Finset.induction_on Q ?_ ?_
    · intro _
      simpa using Cardinal.aleph0_pos.trans aleph0_lt_mk_cantor
    · intro a Q' ha ih hQ
      have ha_lt : #((S ∩ f a : Set CantorSpace)) < #CantorSpace :=
        hQ a (Finset.mem_insert_self a Q')
      have hQ'_lt : #((⋃ p ∈ Q', S ∩ f p : Set CantorSpace)) < #CantorSpace :=
        ih fun p hp => hQ p (Finset.mem_insert_of_mem hp)
      have heq : (⋃ p ∈ insert a Q', S ∩ f p) = (S ∩ f a) ∪ (⋃ p ∈ Q', S ∩ f p) := by
        ext x
        simp [Finset.mem_insert]
      rw [heq]
      exact (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt aleph0_lt_mk_cantor.le ha_lt hQ'_lt)
  have hsub : S ⊆ ⋃ p ∈ P, S ∩ f p := by
    intro x hx
    obtain ⟨p, hp, hfx⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨p, hp, hx, hfx⟩
  have hle : #S ≤ #((⋃ p ∈ P, S ∩ f p : Set CantorSpace)) := mk_le_mk_of_subset hsub
  have hltS : #S < #CantorSpace := hle.trans_lt (hlt_union P hlt)
  exact hltS.ne hmk

private theorem mk_sdiff_eq_cantor {A B : Set CantorSpace}
    (hA : #A = #CantorSpace) (hB : #B < #CantorSpace) :
    #((A \ B : Set CantorSpace)) = #CantorSpace := by
  refine le_antisymm (mk_subtype_le _) ?_
  by_contra hlt
  have hlt' : #((A \ B : Set CantorSpace)) < #CantorSpace :=
    lt_of_not_ge hlt
  have hsum : #A ≤ #((A \ B : Set CantorSpace)) + #B := le_mk_sdiff_add_mk A B
  have hltA : #A < #CantorSpace :=
    hsum.trans_lt (Cardinal.add_lt_of_lt aleph0_lt_mk_cantor.le hlt' hB)
  exact hltA.ne hA

private theorem cantor_polish : PolishSpace CantorSpace := ⟨⟩

private theorem fin_prod_polish (k : ℕ) : PolishSpace (Fin (k + 1) × CantorSpace) := ⟨⟩

private theorem exists_polish_avoiding_finset (F : Finset (Set CantorSpace))
    (hF : ∀ s ∈ F, s ∉ C) :
    ∃ t : TopologicalSpace CantorSpace, @PolishSpace CantorSpace t ∧
      ∀ s ∈ F, ¬ @IsGδ CantorSpace t s := by
  classical
  have hPolishCantor : PolishSpace CantorSpace := cantor_polish
  let F' : Finset (Set CantorSpace) := F.filter (fun s => #((sᶜ : Set CantorSpace)) = #CantorSpace)
  have h_not_in_F' : ∀ s ∈ F, s ∉ F' → ∀ t : TopologicalSpace CantorSpace,
      @PolishSpace CantorSpace t → ¬ @IsGδ CantorSpace t s := by
    intro s hsF hsF' t ht
    have hnotC : s ∉ C := hF s hsF
    have hunc : ¬ sᶜ.Countable := fun hc => hnotC (Or.inr hc)
    have hne : #((sᶜ : Set CantorSpace)) ≠ #CantorSpace := by
      intro heq
      exact hsF' (Finset.mem_filter.mpr ⟨hsF, heq⟩)
    have hlt : #((sᶜ : Set CantorSpace)) < #CantorSpace :=
      lt_of_le_of_ne (mk_subtype_le _) hne
    exact not_isGδ_of_compl_lt_mk ht hunc hlt
  by_cases hF'empty : F' = ∅
  · refine ⟨inferInstance, hPolishCantor, fun s hs => ?_⟩
    have hsF' : s ∉ F' := by simp [hF'empty]
    exact h_not_in_F' s hs hsF' inferInstance hPolishCantor
  · have hF'ne : F'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF'empty
    let k := F'.card
    have hk : 0 < k := Finset.card_pos.mpr hF'ne
    let eF : Fin k ≃ F' := (Finset.equivFin F').symm
    let s : Fin k → Set CantorSpace := fun j => (eF j).1
    have hs_notC : ∀ j, s j ∉ C := fun j => hF (s j) (Finset.mem_filter.mp (eF j).2).1
    have hs_inf : ∀ j, (s j).Infinite := fun j hfin => hs_notC j (Or.inl hfin)
    have hs_compl_mk : ∀ j, #((s j)ᶜ : Set CantorSpace) = #CantorSpace :=
      fun j => (Finset.mem_filter.mp (eF j).2).2
    let pat : CantorSpace → (Fin k → Bool) := fun x j => decide (x ∈ s j)
    let Atom : (Fin k → Bool) → Set CantorSpace := fun p => pat ⁻¹' {p}
    have hatom_disj : ∀ {p q}, p ≠ q → Disjoint (Atom p) (Atom q) := by
      intro p q hpq
      refine disjoint_left.mpr fun x hxp hxq => hpq ?_
      change pat x = p at hxp
      change pat x = q at hxq
      exact hxp.symm.trans hxq
    have hp_exists : ∀ j : Fin k, ∃ p : Fin k → Bool, p j = true ∧ (Atom p).Infinite := by
      intro j
      let P := (Finset.univ : Finset (Fin k → Bool)).filter (fun p => p j = true)
      have hcov : s j ⊆ ⋃ p ∈ P, Atom p := by
        intro x hx
        refine mem_iUnion₂.mpr ⟨pat x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact decide_eq_true hx
      obtain ⟨p, hpP, hinf⟩ := exists_in_finite_cover_infinite hcov (hs_inf j)
      have hpj : p j = true := (Finset.mem_filter.mp hpP).2
      have hinter : s j ∩ Atom p = Atom p := by
        ext x
        simp only [mem_inter_iff, and_iff_right_iff_imp]
        intro hxp
        change pat x = p at hxp
        have hj : pat x j = true := by rw [hxp]; exact hpj
        exact of_decide_eq_true hj
      rw [hinter] at hinf
      exact ⟨p, hpj, hinf⟩
    have hq_exists : ∀ j : Fin k, ∃ q : Fin k → Bool, q j = false ∧ #(Atom q : Set CantorSpace) = #CantorSpace := by
      intro j
      let P := (Finset.univ : Finset (Fin k → Bool)).filter (fun q => q j = false)
      have hcov : (s j)ᶜ ⊆ ⋃ q ∈ P, Atom q := by
        intro x hx
        refine mem_iUnion₂.mpr ⟨pat x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact decide_eq_false hx
      obtain ⟨q, hqP, hmk⟩ := exists_in_finite_cover_mk_eq hcov (hs_compl_mk j)
      have hqj : q j = false := (Finset.mem_filter.mp hqP).2
      have hinter : (s j)ᶜ ∩ Atom q = Atom q := by
        ext x
        simp only [mem_inter_iff, and_iff_right_iff_imp]
        intro hxq
        change pat x = q at hxq
        have hj : pat x j = false := by rw [hxq]; exact hqj
        exact of_decide_eq_false hj
      rw [hinter] at hmk
      exact ⟨q, hqj, hmk⟩
    choose p_map hp_true hp_inf using hp_exists
    choose q_map hq_false hq_mk using hq_exists
    let hemb_pat : ∀ p : Fin k → Bool, (Atom p).Infinite → ℕ ↪ Atom p :=
      fun p hp => Set.Infinite.natEmbedding (Atom p) hp
    let e_D : D ≃ ℕ := Classical.choice D_equiv_nat
    let e_Dc : (Dᶜ : Set CantorSpace) ≃ CantorSpace := Classical.choice D_compl_equiv_cantor
    let q_fun : Fin k → D → CantorSpace :=
      fun j d => (hemb_pat (p_map j) (hp_inf j) (k * e_D d + j.1) : CantorSpace)
    have hq_mem_atom : ∀ j d, q_fun j d ∈ Atom (p_map j) :=
      fun j d => (hemb_pat (p_map j) (hp_inf j) (k * e_D d + j.1)).2
    have hq_mem_s : ∀ j d, q_fun j d ∈ s j := by
      intro j d
      have ha : pat (q_fun j d) = p_map j := hq_mem_atom j d
      have ht : pat (q_fun j d) j = true := by rw [ha]; exact hp_true j
      exact of_decide_eq_true ht
    have hq_same_pat : ∀ {p₁ p₂} (hp₁ : (Atom p₁).Infinite) (hp₂ : (Atom p₂).Infinite),
        p₁ = p₂ → ∀ {n₁ n₂ : ℕ},
        (hemb_pat p₁ hp₁ n₁ : CantorSpace) = (hemb_pat p₂ hp₂ n₂ : CantorSpace) → n₁ = n₂ := by
      rintro p₁ p₂ hp₁ hp₂ rfl n₁ n₂ h
      exact (hemb_pat p₁ hp₁).injective (Subtype.ext h)
    have hq_inj : ∀ {j₁ j₂ d₁ d₂}, q_fun j₁ d₁ = q_fun j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂ := by
      intro j₁ j₂ d₁ d₂ heq
      have hp_eq : p_map j₁ = p_map j₂ := by
        by_contra hne
        exact (hatom_disj hne).notMem_of_mem_left (hq_mem_atom j₁ d₁) (heq ▸ hq_mem_atom j₂ d₂)
      have hnat : k * e_D d₁ + j₁.1 = k * e_D d₂ + j₂.1 :=
        hq_same_pat (hp_inf j₁) (hp_inf j₂) hp_eq heq
      have hmod := congr_arg (· % k) hnat
      have hmod1 : (k * e_D d₁ + j₁.1) % k = j₁.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2]
      have hmod2 : (k * e_D d₂ + j₂.1) % k = j₂.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
      have hj_val : j₁.1 = j₂.1 := hmod1.symm.trans (hmod.trans hmod2)
      have hj : j₁ = j₂ := Fin.ext hj_val
      have hmul : k * e_D d₁ = k * e_D d₂ := by omega
      exact ⟨hj, e_D.injective (Nat.eq_of_mul_eq_mul_left hk hmul)⟩
    have : Countable D := D_countable.to_subtype
    let Q_all : Set CantorSpace := ⋃ j : Fin k, range (q_fun j)
    have hQ_all_cnt : Q_all.Countable := countable_iUnion fun j => countable_range (q_fun j)
    have hQ_all_lt : #Q_all < #CantorSpace :=
      (Cardinal.le_aleph0_iff_set_countable.mpr hQ_all_cnt).trans_lt aleph0_lt_mk_cantor
    have hprod_mk : #(Fin (k + 1) × CantorSpace) = #CantorSpace := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin]
      exact Cardinal.mul_eq_right aleph0_lt_mk_cantor.le
        (le_trans (@Cardinal.natCast_lt_aleph0 (k + 1)).le aleph0_lt_mk_cantor.le) (by simp)
    have hpsi_exists : ∀ q : Fin k → Bool, #(Atom q : Set CantorSpace) = #CantorSpace →
        Nonempty ((Fin (k + 1) × CantorSpace) ≃ (Atom q \ Q_all : Set CantorSpace)) := by
      intro q hq
      have hdiff : #((Atom q \ Q_all : Set CantorSpace)) = #CantorSpace :=
        mk_sdiff_eq_cantor hq hQ_all_lt
      exact Cardinal.eq.mp (hprod_mk.trans hdiff.symm)
    let ψ_pat : ∀ q : Fin k → Bool, #(Atom q : Set CantorSpace) = #CantorSpace →
        (Fin (k + 1) × CantorSpace) ≃ (Atom q \ Q_all : Set CantorSpace) :=
      fun q hq => Classical.choice (hpsi_exists q hq)
    let i_fun : Fin k → (Dᶜ : Set CantorSpace) → CantorSpace :=
      fun j d => (ψ_pat (q_map j) (hq_mk j) (j.castSucc, e_Dc d)).1
    have hi_mem_diff : ∀ j d, i_fun j d ∈ Atom (q_map j) \ Q_all :=
      fun j d => (ψ_pat (q_map j) (hq_mk j) (j.castSucc, e_Dc d)).2
    have hi_mem_compl : ∀ j d, i_fun j d ∈ (s j)ᶜ := by
      intro j d
      have ha : pat (i_fun j d) = q_map j := (hi_mem_diff j d).1
      have hf : pat (i_fun j d) j = false := by rw [ha]; exact hq_false j
      exact of_decide_eq_false hf
    have hi_same_pat : ∀ {q₁ q₂} (hq₁ : #(Atom q₁ : Set CantorSpace) = #CantorSpace)
        (hq₂ : #(Atom q₂ : Set CantorSpace) = #CantorSpace), q₁ = q₂ →
        ∀ {a b : Fin (k + 1) × CantorSpace},
        (ψ_pat q₁ hq₁ a).1 = (ψ_pat q₂ hq₂ b).1 → a = b := by
      rintro q₁ q₂ hq₁ hq₂ rfl a b h
      exact (ψ_pat q₁ hq₁).injective (Subtype.ext h)
    have hi_inj : ∀ {j₁ j₂ d₁ d₂}, i_fun j₁ d₁ = i_fun j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂ := by
      intro j₁ j₂ d₁ d₂ heq
      have hq_eq : q_map j₁ = q_map j₂ := by
        by_contra hne
        exact (hatom_disj hne).notMem_of_mem_left (hi_mem_diff j₁ d₁).1 (heq ▸ (hi_mem_diff j₂ d₂).1)
      have hpair := hi_same_pat (hq_mk j₁) (hq_mk j₂) hq_eq heq
      have hj : j₁ = j₂ := Fin.castSucc_injective k (Prod.ext_iff.mp hpair).1
      have hd : d₁ = d₂ := e_Dc.injective (Prod.ext_iff.mp hpair).2
      exact ⟨hj, hd⟩
    have hq_ne_hi : ∀ j₁ d₁ j₂ d₂, q_fun j₁ d₁ ≠ i_fun j₂ d₂ := by
      intro j₁ d₁ j₂ d₂ heq
      have hmemQ : q_fun j₁ d₁ ∈ Q_all := mem_iUnion.mpr ⟨j₁, mem_range_self d₁⟩
      exact (hi_mem_diff j₂ d₂).2 (heq ▸ hmemQ)
    let R : Set CantorSpace := (⋃ j : Fin k, range (q_fun j) ∪ range (i_fun j))ᶜ
    let j₀ : Fin k := ⟨0, hk⟩
    let res_inj : CantorSpace → R := fun x =>
      ⟨(ψ_pat (q_map j₀) (hq_mk j₀) (Fin.last k, x)).1, by
        intro hmem
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
        have hdiff := (ψ_pat (q_map j₀) (hq_mk j₀) (Fin.last k, x)).2
        rcases hj with ⟨d, hd⟩ | ⟨d, hd⟩
        · have hmemQ : (ψ_pat (q_map j₀) (hq_mk j₀) (Fin.last k, x)).1 ∈ Q_all :=
            mem_iUnion.mpr ⟨j, hd ▸ mem_range_self d⟩
          exact hdiff.2 hmemQ
        · have hq_eq : q_map j = q_map j₀ := by
            by_contra hne
            exact (hatom_disj hne).notMem_of_mem_left (hi_mem_diff j d).1 (hd ▸ hdiff.1)
          have hpair := hi_same_pat (hq_mk j) (hq_mk j₀) hq_eq hd
          exact Fin.castSucc_ne_last j (Prod.ext_iff.mp hpair).1⟩
    have hres_inj : Function.Injective res_inj := by
      intro a b hab
      have hpair := hi_same_pat (hq_mk j₀) (hq_mk j₀) rfl (congr_arg (fun z : R => z.1) hab)
      exact (Prod.ext_iff.mp hpair).2
    have hR_mk : #R = #CantorSpace :=
      le_antisymm (mk_subtype_le _) (mk_le_of_injective hres_inj)
    let r_equiv : CantorSpace ≃ R := Classical.choice (Cardinal.eq.mp hR_mk.symm)
    let eInv : Fin (k + 1) × CantorSpace → CantorSpace := fun p =>
      Fin.lastCases (fun x => (r_equiv x : CantorSpace))
        (fun j x => if hx : x ∈ D then q_fun j ⟨x, hx⟩ else i_fun j ⟨x, hx⟩) p.1 p.2
    have hbij : Function.Bijective eInv := by
      constructor
      · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
        dsimp [eInv] at heq
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last] at heq
            exact Prod.ext rfl (r_equiv.injective (Subtype.ext heq))
          | cast j₂ =>
            exfalso
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
            have hr : (r_equiv x₁ : CantorSpace) ∈ R := (r_equiv x₁).2
            apply hr
            refine mem_iUnion.mpr ⟨j₂, ?_⟩
            by_cases hx₂ : x₂ ∈ D
            · rw [dif_pos hx₂] at heq
              exact Or.inl ⟨⟨x₂, hx₂⟩, heq.symm⟩
            · rw [dif_neg hx₂] at heq
              exact Or.inr ⟨⟨x₂, hx₂⟩, heq.symm⟩
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last =>
            exfalso
            simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at heq
            have hr : (r_equiv x₂ : CantorSpace) ∈ R := (r_equiv x₂).2
            apply hr
            refine mem_iUnion.mpr ⟨j₁, ?_⟩
            by_cases hx₁ : x₁ ∈ D
            · rw [dif_pos hx₁] at heq
              exact Or.inl ⟨⟨x₁, hx₁⟩, heq⟩
            · rw [dif_neg hx₁] at heq
              exact Or.inr ⟨⟨x₁, hx₁⟩, heq⟩
          | cast j₂ =>
            simp only [Fin.lastCases_castSucc] at heq
            by_cases hx₁ : x₁ ∈ D <;> by_cases hx₂ : x₂ ∈ D
            · rw [dif_pos hx₁, dif_pos hx₂] at heq
              obtain ⟨hj, hd⟩ := hq_inj heq
              exact Prod.ext (congrArg Fin.castSucc hj) (congr_arg Subtype.val hd)
            · rw [dif_pos hx₁, dif_neg hx₂] at heq
              exact False.elim (hq_ne_hi j₁ ⟨x₁, hx₁⟩ j₂ ⟨x₂, hx₂⟩ heq)
            · rw [dif_neg hx₁, dif_pos hx₂] at heq
              exact False.elim (hq_ne_hi j₂ ⟨x₂, hx₂⟩ j₁ ⟨x₁, hx₁⟩ heq.symm)
            · rw [dif_neg hx₁, dif_neg hx₂] at heq
              obtain ⟨hj, hd⟩ := hi_inj heq
              exact Prod.ext (congrArg Fin.castSucc hj) (congr_arg Subtype.val hd)
      · intro y
        by_cases hy : y ∈ ⋃ j : Fin k, range (q_fun j) ∪ range (i_fun j)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
          rcases hj with ⟨⟨x, hx⟩, h⟩ | ⟨⟨x, hx⟩, h⟩
          · refine ⟨(j.castSucc, x), ?_⟩
            dsimp [eInv]
            rw [Fin.lastCases_castSucc, dif_pos hx]
            exact h
          · refine ⟨(j.castSucc, x), ?_⟩
            dsimp [eInv]
            rw [Fin.lastCases_castSucc, dif_neg hx]
            exact h
        · have hyR : y ∈ R := hy
          refine ⟨(Fin.last k, r_equiv.symm ⟨y, hyR⟩), ?_⟩
          simp [eInv, Fin.lastCases_last]
    let instProd : TopologicalSpace (Fin (k + 1) × CantorSpace) := inferInstance
    let e : CantorSpace ≃ Fin (k + 1) × CantorSpace := (Equiv.ofBijective eInv hbij).symm
    let t : TopologicalSpace CantorSpace := TopologicalSpace.induced e instProd
    have hPolishProd : @PolishSpace (Fin (k + 1) × CantorSpace) instProd := fin_prod_polish k
    have ht_polish : @PolishSpace CantorSpace t :=
      @Equiv.polishSpace_induced CantorSpace (Fin (k + 1) × CantorSpace) instProd hPolishProd e
    refine ⟨t, ht_polish, fun s' hs' => ?_⟩
    by_cases hs'F' : s' ∈ F'
    · let j : Fin k := eF.symm ⟨s', hs'F'⟩
      have hsj : s j = s' := congr_arg Subtype.val (eF.apply_symm_apply ⟨s', hs'F'⟩)
      rw [← hsj]
      intro hsG
      let g : CantorSpace → CantorSpace := fun x => eInv (j.castSucc, x)
      have hg_cont : @Continuous CantorSpace CantorSpace Pi.topologicalSpace t g := by
        rw [@continuous_induced_rng (f := e) (g := g) (t₂ := instProd) (t₁ := Pi.topologicalSpace)]
        have hcomp : e ∘ g = fun x => (j.castSucc, x) := by
          funext x
          exact (Equiv.ofBijective eInv hbij).left_inv (j.castSucc, x)
        exact hcomp.symm ▸ continuous_fin_section j.castSucc
      have hpre : g ⁻¹' s j = D := by
        ext x
        change eInv (j.castSucc, x) ∈ s j ↔ x ∈ D
        dsimp [eInv]
        rw [Fin.lastCases_castSucc]
        by_cases hx : x ∈ D
        · rw [dif_pos hx]
          exact ⟨fun _ => hx, fun _ => hq_mem_s j ⟨x, hx⟩⟩
        · rw [dif_neg hx]
          exact ⟨fun hsx => False.elim ((hi_mem_compl j ⟨x, hx⟩) hsx), fun hx' => False.elim (hx hx')⟩
      have hDG : @IsGδ CantorSpace Pi.topologicalSpace D := by
        rw [← hpre]
        exact @IsGδ.preimage CantorSpace CantorSpace Pi.topologicalSpace t g (s j) hg_cont hsG
      exact D_not_isGδ hDG
    · exact h_not_in_F' s' hs' hs'F' t ht_polish

private theorem not_char_realizable : ¬ Characterizable (@Realizable CantorSpace) := by
  rintro ⟨rules, hrules⟩
  have hnotC : ¬ ∀ rule ∈ rules, Satisfies C rule := by
    intro hsat
    exact not_realizable_C ((hrules C).mpr hsat)
  have hex : ∃ rule ∈ rules, ¬ Satisfies C rule := by
    by_contra h
    apply hnotC
    intro rule hr
    by_contra hns
    exact h ⟨rule, hr, hns⟩
  obtain ⟨rule, hrule, hnsat⟩ := hex
  have hprem : rule.premises ⊆ C := by
    by_contra hsub
    exact hnsat fun hsub' => False.elim (hsub hsub')
  have hconcl : ∀ s ∈ rule.conclusions, s ∉ C := by
    intro s hs hsC
    exact hnsat fun _ => ⟨s, hs, hsC⟩
  obtain ⟨t, ht_polish, ht_avoid⟩ := exists_polish_avoiding_finset rule.conclusions hconcl
  let G : Set (Set CantorSpace) := {s | @IsGδ CantorSpace t s}
  have hG_real : Realizable G := ⟨t, fun _ => Iff.rfl⟩
  have hsat : Satisfies G rule := (hrules G).mp hG_real rule hrule
  have hpremG : rule.premises ⊆ G := hprem.trans (C_subset_of_polish ht_polish)
  obtain ⟨s, hs, hsG⟩ := hsat hpremG
  exact ht_avoid s hs hsG

private theorem not_char_polish : ¬ Characterizable (@PolishRealizable CantorSpace) := by
  rintro ⟨rules, hrules⟩
  have hnotC : ¬ ∀ rule ∈ rules, Satisfies C rule := by
    intro hsat
    apply not_realizable_C
    obtain ⟨t, _, ht⟩ := (hrules C).mpr hsat
    exact ⟨t, ht⟩
  have hex : ∃ rule ∈ rules, ¬ Satisfies C rule := by
    by_contra h
    apply hnotC
    intro rule hr
    by_contra hns
    exact h ⟨rule, hr, hns⟩
  obtain ⟨rule, hrule, hnsat⟩ := hex
  have hprem : rule.premises ⊆ C := by
    by_contra hsub
    exact hnsat fun hsub' => False.elim (hsub hsub')
  have hconcl : ∀ s ∈ rule.conclusions, s ∉ C := by
    intro s hs hsC
    exact hnsat fun _ => ⟨s, hs, hsC⟩
  obtain ⟨t, ht_polish, ht_avoid⟩ := exists_polish_avoiding_finset rule.conclusions hconcl
  let G : Set (Set CantorSpace) := {s | @IsGδ CantorSpace t s}
  have hG_real : PolishRealizable G := ⟨t, ht_polish, fun _ => Iff.rfl⟩
  have hsat : Satisfies G rule := (hrules G).mp hG_real rule hrule
  have hpremG : rule.premises ⊆ G := hprem.trans (C_subset_of_polish ht_polish)
  obtain ⟨s, hs, hsG⟩ := hsat hpremG
  exact ht_avoid s hs hsG

theorem main_proof :
    (¬ ∀ X : Type, Characterizable (@Realizable X)) ∧
    (¬ ∀ X : Type, Characterizable (@PolishRealizable X)) :=
  ⟨fun h => not_char_realizable (h CantorSpace), fun h => not_char_polish (h CantorSpace)⟩

end MO109191Proof

/-- Neither arbitrary nor Polish G-delta families are characterizable by positive universal closure rules. -/
theorem OMA.solution : type_of% @OMA.S_mo_109191.main :=
  MO109191Proof.main_proof
