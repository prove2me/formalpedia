-- Prove2me | Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_TriangularProducts_prod_rootPat
-- name    : Formalism.L2.SG.TriangularProducts.prod_rootPat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:35.047146+00:00
-- url     : https://prove2.me/theorems/ebb4757f-97c1-58d2-8456-86a0d3646398
-- title:
--   Triangular Products: prod root Pat
-- statement:
--   The Triangular Products construction uses the prod root Pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L102-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L102-L126

import Mathlib
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TriangularProducts

theorem Formalism.L2.SG.TriangularProducts.prod_rootPat {M : Type*} [CommMonoid M] {r : ℕ} (γ : Formalism.MainNotions.S.Point ℂ (r + 1)) (F : ℕ → M) :
    ∏ q ∈ Formalism.MainNotions.S.rootPat γ, F (q.2.val - q.1.val) =
      (γ.1.map fun b => ∏ m ∈ Ico 1 b.2, F m ^ (b.2 - m)).prod := by sorry
