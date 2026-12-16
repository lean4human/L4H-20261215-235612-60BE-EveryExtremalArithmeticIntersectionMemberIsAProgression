import Target

open Finset

theorem legal_card_le_one_at_two (family : Finset (Finset ℕ))
    (hl : siso81LegalFamily 2 2 family) : family.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro A hA B hB
  by_contra hne
  obtain ⟨a, step, length, hs, hd, hEq⟩ := hl.2 A hA B hB hne
  have hinter : (A ∩ B).card = length := by
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel hij)
  have hAS := Finset.mem_powerset.mp (hl.1 hA)
  have hBS := Finset.mem_powerset.mp (hl.1 hB)
  have hground : (Finset.Icc 1 2 : Finset ℕ).card = 2 := by decide
  have hcap : (A ∩ B : Finset ℕ) = Finset.Icc 1 2 :=
    Finset.eq_of_subset_of_card_le (Finset.inter_subset_left.trans hAS) (by omega)
  exact hne ((Finset.Subset.antisymm hAS (hcap ▸ Finset.inter_subset_left)).trans
    (Finset.Subset.antisymm hBS (hcap ▸ Finset.inter_subset_right)).symm)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  let F : Finset (Finset ℕ) := {{1}}
  have hF : siso81LegalFamily 2 2 F := by
    constructor
    · intro A hA
      have hA' : A = {1} := Finset.mem_singleton.mp hA
      subst A
      decide
    · intro A ha B hb hne
      exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have upper : siso81MaxLegalCard 2 2 ≤ 1 := by
    unfold siso81MaxLegalCard
    have hex : {size : ℕ | ∃ family : Finset (Finset ℕ),
        siso81LegalFamily 2 2 family ∧ family.card = size}.Nonempty := ⟨1, F, hF, rfl⟩
    apply csSup_le hex
    rintro _ ⟨family, hl, rfl⟩
    exact legal_card_le_one_at_two family hl
  have hbdd : BddAbove {size : ℕ | ∃ family : Finset (Finset ℕ),
      siso81LegalFamily 2 2 family ∧ family.card = size} :=
    ⟨1, by rintro _ ⟨family, hl, rfl⟩; exact legal_card_le_one_at_two family hl⟩
  have hmax : F.card = siso81MaxLegalCard 2 2 := by
    apply le_antisymm (le_csSup hbdd ⟨F,hF,rfl⟩)
    rw [show F.card = 1 by decide]
    exact upper
  obtain ⟨a,s,k,hs,hk,he⟩ := h 2 2 (by decide) (by decide) F hF hmax {1} (by simp [F])
  have hinj : Function.Injective (fun j : ℕ => a+j*s) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel hij)
  have hc := congrArg Finset.card he
  simp [Finset.card_image_of_injective _ hinj] at hc
  omega
