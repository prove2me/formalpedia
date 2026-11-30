-- Prove2me | Theorems.hex_fa.hex_25.Thm_Formalism_MainNotions_RamifiedCoefficientChains_length_le_of_filtration
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.length_le_of_filtration
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:56.451148+00:00
-- url     : https://prove2.me/theorems/fa259dfb-8669-5cc0-93f8-7f4d74fab2fc
-- title:
--   Ramified Coefficient Chains: length le of filtration
-- statement:
--   The Ramified Coefficient Chains construction uses the length le of filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L213-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L213-L251

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] [IsDomain O]
variable [IsPrincipalIdealRing O] {M : Type} [AddCommGroup M] [Module O M] [Module.Free O M]
  [Module.Finite O M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.length_le_of_filtration (a : O) (P : Submodule O M) (k : ℕ) (Fl : ℕ → Submodule O M) (gen : Finset ℕ)
    (m e e' L kO : ℕ) (hk : Module.length O (O ⧸ Ideal.span {a}) = kO)
    (hF0 : Fl 0 = ⊤) (hF : ∀ i < k, Fl (i + 1) ≤ Fl i) (hgen : gen ⊆ Finset.range k)
    (hgs : ∀ i ∈ gen, ∃ s : Finset M, s.card ≤ m ∧ (↑s : Set M) ⊆ Fl i ∧
        Fl i ≤ Submodule.span O (↑s : Set M) ⊔ Fl (i + 1))
    (hkill : ∀ x : M, a ^ e' • x ∈ P)
    (hlen : ∀ i < k, i ∉ gen →
      Module.length O (↥(Fl i) ⧸ (Fl (i + 1) ⊔ P).comap (Fl i).subtype) ≤ (L : ℕ∞))
    (hlast : ∀ x ∈ Fl k, a ^ e • x ∈ P) :
    Module.length O (M ⧸ P) ≤
      ((Module.finrank O M * e * kO + gen.card * (m * e' * kO) + (k - gen.card) * L : ℕ) : ℕ∞) := by sorry
