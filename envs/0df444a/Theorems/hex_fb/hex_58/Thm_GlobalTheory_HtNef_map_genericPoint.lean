-- Prove2me | Theorems.hex_fb.hex_58.Thm_GlobalTheory_HtNef_map_genericPoint
-- name    : GlobalTheory.HtNef.map_genericPoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T07:15:08.218496+00:00
-- url     : https://prove2.me/theorems/fb58e651-537f-59b9-8a9e-5ae9ce71c055
-- title:
--   Ht Nef: map generic Point
-- statement:
--   The Ht Nef construction uses the map generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOverAntitoneComb.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOverAntitoneComb.lean#L40-L49

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegree
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNormsStatement
import Definitions.hex_ff.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCoversStatement
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_b2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetrizedBundleNefAntitoneStatement
import Definitions.hex_94.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefHermitianBundlePullbackStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOfSurjectivePullbackNefStatement
import Definitions.hex_4a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverAntitoneComb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c0.hex_e0.Thm_GlobalTheory_HtGen_SplitCover_map_genericPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtNef
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.HtNef.map_genericPoint {V' V : Cover Y} (g : V'.G ⟶ V.G) (h : g ≫ V.π = V'.π) :
    g (genericPoint V'.G) = genericPoint V.G := by sorry
