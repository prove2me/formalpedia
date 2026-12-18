-- Prove2me | Theorems.hex_fb.hex_a2.Thm_GlobalTheory_HTCount_sub_smul_mul_sub_smul_eq_zero_of_quadratic
-- name    : GlobalTheory.HTCount.sub_smul_mul_sub_smul_eq_zero_of_quadratic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:27:18.249696+00:00
-- url     : https://prove2.me/theorems/fba247d9-467a-5cc4-8e43-facdf3112957
-- title:
--   HTCount: sub smul mul sub smul eq zero of quadratic
-- statement:
--   The HTCount construction uses the sub smul mul sub smul eq zero of quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorKodairaSpencerDirectionsDim.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorKodairaSpencerDirectionsDim.lean#L14-L21

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_69.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerSkewDimSemisimpleTwoRootsStatement
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartDeformationDimStatement
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPairingSkewHodgeLagrangianStatement
import Definitions.hex_2f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPolarisationPairingNondegenerateStatement
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjointStatement
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorKodairaSpencerDirectionsDim
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_HomogCob_hX
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.HTCount

theorem GlobalTheory.HTCount.sub_smul_mul_sub_smul_eq_zero_of_quadratic {k E : Type*} [Field k] [Ring E] [Algebra k E] (X : E) (tr nm : ℤ) (r r' : k)
    (hX : X * X = (tr : E) * X - (nm : E)) (hs : r + r' = tr) (hp : r * r' = nm) :
    (X - r • (1 : E)) * (X - r' • (1 : E)) = 0 := by sorry
