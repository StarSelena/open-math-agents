import OMAStatements.S_mo_436352
import Mathlib.Data.Sum.Order

section

open Set

/-- The order sum of the natural numbers and their reverse, with the upper-set topology. -/
private abbrev GapSpace := ℕ ⊕ₗ ℕᵒᵈ

local instance : TopologicalSpace GapSpace where
  IsOpen := IsUpperSet
  isOpen_univ := isUpperSet_univ
  isOpen_inter _ _ := IsUpperSet.inter
  isOpen_sUnion _ := isUpperSet_sUnion

/-- An open cover contains an open set containing the bottom element, which covers everything. -/
local instance : CompactSpace GapSpace where
  isCompact_univ := isCompact_of_finite_subcover fun U hU hcover => by
    classical
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (⊥ : GapSpace)))
    refine ⟨{i}, ?_⟩
    intro x _
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_singleton_self i,
      (show IsUpperSet (U i) from hU i) bot_le hi⟩⟩

local instance : T0Space GapSpace :=
  (t0Space_iff_inseparable GapSpace).mpr fun x y h =>
    le_antisymm
      ((h.mem_open_iff (show IsOpen (Ici x) from isUpperSet_Ici x)).mp (mem_Ici.mpr le_rfl))
      ((h.mem_open_iff (show IsOpen (Ici y) from isUpperSet_Ici y)).mpr (mem_Ici.mpr le_rfl))

/-- Extend by the top element, which belongs to every nonempty open set. -/
private theorem extendsFromClosed {Y : Type} [TopologicalSpace Y] {A : Set Y}
    (hA : IsClosed A) (f : C(A, GapSpace)) : ∃ g : C(Y, GapSpace), ∀ a : A, g a = f a := by
  classical
  let g : Y → GapSpace := fun y => if hy : y ∈ A then f ⟨y, hy⟩ else ⊤
  have hg : Continuous g := by
    rw [continuous_def]
    intro U hU
    by_cases h : U.Nonempty
    · obtain ⟨x, hx⟩ := h
      have htop : (⊤ : GapSpace) ∈ U := (show IsUpperSet U from hU) (le_top (a := x)) hx
      have hpre : (g ⁻¹' U)ᶜ = Subtype.val '' (f ⁻¹' U)ᶜ := by
        ext y
        constructor
        · intro hy
          have hyA : y ∈ A := by
            by_contra hnot
            exact hy (show g y ∈ U by simpa [g, hnot] using htop)
          refine ⟨⟨y, hyA⟩, ?_, rfl⟩
          have hgy : g y ∉ U := hy
          simpa [g, hyA] using hgy
        · rintro ⟨a, ha, rfl⟩
          change g (a : Y) ∉ U
          simpa [g, a.property] using (show f a ∉ U from ha)
      rw [← isClosed_compl_iff, hpre]
      exact hA.isClosedMap_subtype_val _ (hU.preimage f.continuous).isClosed_compl
    · rw [not_nonempty_iff_eq_empty.mp h, preimage_empty]
      exact isOpen_empty
  exact ⟨⟨g, hg⟩, fun a => by simp [g, a.property]⟩

/-- Apply successor to the index on each of the two chains. -/
private def shift : GapSpace → GapSpace
  | .inlₗ n => .inlₗ n.succ
  | .inrₗ n => .inrₗ (OrderDual.toDual (OrderDual.ofDual n).succ)

private theorem shift_monotone : Monotone shift := by
  intro x y h
  cases h with
  | inl h => exact Sum.Lex.inl (Nat.succ_le_succ h)
  | inr h => exact Sum.Lex.inr (Nat.succ_le_succ h)
  | sep _ _ => exact Sum.Lex.sep _ _

private def shiftMap : C(GapSpace, GapSpace) :=
  ⟨shift, continuous_def.mpr fun U hU => (show IsUpperSet U from hU).preimage shift_monotone⟩

private theorem shift_ne_self (x : GapSpace) : shiftMap x ≠ x := by
  cases x with
  | inl n => exact fun h => Nat.succ_ne_self n (Sum.inl.inj h)
  | inr n => exact fun h => Nat.succ_ne_self (OrderDual.ofDual n) (Sum.inr.inj h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436352.main) := by
  intro claim
  have hExt : OMA.S_mo_436352.IsAENormal GapSpace :=
    fun _ _ _ _ hA f => extendsFromClosed hA f
  obtain ⟨x, hx⟩ := claim GapSpace hExt shiftMap
  exact shift_ne_self x hx

end
