import Mathlib

def siso81ArithmeticProgressionAtLeast (minLength : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a step length : ℕ, 0 < step ∧ minLength ≤ length ∧
    S = (Finset.range length).image (fun j => a + j * step)

def siso81LegalFamily (n d : ℕ) (family : Finset (Finset ℕ)) : Prop :=
  family ⊆ (Finset.Icc 1 n).powerset ∧
    (∀ A ∈ family, ∀ B ∈ family, A ≠ B →
      siso81ArithmeticProgressionAtLeast d (A ∩ B))

noncomputable def siso81MaxLegalCard (n d : ℕ) : ℕ :=
  sSup {size : ℕ | ∃ family : Finset (Finset ℕ),
    siso81LegalFamily n d family ∧ family.card = size}

def wishpool_target_prop : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 2 ≤ d →
    ∀ family : Finset (Finset ℕ), siso81LegalFamily n d family →
      family.card = siso81MaxLegalCard n d →
      ∀ A ∈ family, siso81ArithmeticProgressionAtLeast 2 A
