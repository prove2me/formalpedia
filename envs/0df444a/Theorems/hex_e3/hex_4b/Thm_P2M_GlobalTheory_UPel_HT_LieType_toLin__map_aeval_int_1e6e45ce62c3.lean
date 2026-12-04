-- Prove2me | Theorems.hex_e3.hex_4b.Thm_P2M_GlobalTheory_UPel_HT_LieType_toLin__map_aeval_int_1e6e45ce62c3
-- name    : P2M_GlobalTheory_UPel_HT_LieType_toLin__map_aeval_int_1e6e45ce62c3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:44.275483+00:00
-- url     : https://prove2.me/theorems/e34bd3d2-eb38-558c-80a6-dbaf431eebae
-- title:
--   P2 M Global Theory UPel HT Lie Type to Lin  map aeval int 1e6e45ce62c3: P2 M Global Theory UPel HT Lie Type to Lin  map aeval int 1e6e45ce62c3
-- statement:
--   The P2 M Global Theory UPel HT Lie Type to Lin  map aeval int 1e6e45ce62c3 construction uses the P2 M Global Theory UPel HT Lie Type to Lin  map aeval int 1e6e45ce62c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceRingOfIntegersActionSumEmbeddingsEigenspace.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceRingOfIntegersActionSumEmbeddingsEigenspace.lean#L14-L19

import Mathlib
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEigSp
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_be.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionSumEmbeddingsEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType
open Polynomial

theorem P2M_GlobalTheory_UPel_HT_LieType_toLin__map_aeval_int_1e6e45ce62c3 {F : Type} [Field F] [NumberField F] {g : ℕ}
    (φ : 𝓞 F →+* Matrix (Fin g) (Fin g) ℂ) (x : 𝓞 F) (p : ℤ[X]) :
    Matrix.toLin' (φ (aeval x p)) = aeval (Matrix.toLin' (φ x)) (p.map (algebraMap ℤ ℂ)) := by sorry

alias «GlobalTheory».«UPel».«HT».«LieType».«toLin'_map_aeval_int» := P2M_GlobalTheory_UPel_HT_LieType_toLin__map_aeval_int_1e6e45ce62c3
