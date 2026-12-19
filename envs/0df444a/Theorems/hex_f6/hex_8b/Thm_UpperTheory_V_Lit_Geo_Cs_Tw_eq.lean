-- Prove2me | Theorems.hex_f6.hex_8b.Thm_UpperTheory_V_Lit_Geo_Cs_Tw_eq
-- name    : UpperTheory.V.Lit.Geo.Cs.Tw_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:01:37.11996+00:00
-- url     : https://prove2.me/theorems/f68b6b39-f722-58bb-a821-05bb27cc49ad
-- title:
--   Cs: Tw eq
-- statement:
--   The Cs construction uses the Tw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/CsDefs.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/CsDefs.lean#L104-L110

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsDefs
import Theorems.hex_92.hex_99.Thm_Formalism_L2_Indef_LevelLink_Tw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open scoped TensorProduct ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Geo.Cs
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (U : Subgroup (GL (Fin a) (Af E))) (Ξ : AlgRep E a)

theorem UpperTheory.V.Lit.Geo.Cs.Tw_eq {q : ℕ} (w : Fm U Ξ q) (g h : GL (Fin a) (Cinf E)) (x : GL (Fin a) (Af E)) :
    Tw U Ξ w g x = tp (sand h⁻¹) (mulVecL (Ξ.mat h)) (Tw U Ξ w (g * h) x) := by sorry
