-- Prove2me | Theorems.hex_e6.hex_9d.Thm_GlobalTheory_RealMult_exists_faithfullyFlat_level
-- name    : GlobalTheory.RealMult.exists_faithfullyFlat_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:59.539934+00:00
-- url     : https://prove2.me/theorems/e69de187-9286-5f6c-9687-8bde84faccd8
-- title:
--   Real Mult: exists faithfully Flat level
-- statement:
--   The Real Mult construction uses the exists faithfully Flat level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatCoverWithLevel.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatCoverWithLevel.lean#L9-L14

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatLevelOf
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeRankTwo
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverWithLevel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.RealMult.exists_faithfullyFlat_level :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (N : ℕ), 1 ≤ N →
      ∀ (R : Type) [CommRing R], IsUnit (N : R) → ∀ X : Obj F 𝔠 (Sp R),
        ∃ (R' : Type) (_ : CommRing R') (σ : R →+* R') (X' : Obj F 𝔠 (Sp R')) (φ : X'.A.left ⟶ X.A.left),
          σ.FaithfullyFlat ∧ X'.IsPullBy X (spMap σ) φ ∧ Nonempty (X'.Level N) := by sorry
