-- Prove2me | Theorems.hex_e3.hex_a2.Thm_GlobalTheory_FlagAmple_PlkLoc_det_rows_mul
-- name    : GlobalTheory.FlagAmple.PlkLoc.det_rows_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:54:03.901085+00:00
-- url     : https://prove2.me/theorems/e3a21ca0-5c3f-5ddf-a813-dccdb293e8dd
-- title:
--   Plk Loc: det rows mul
-- statement:
--   The Plk Loc construction uses the det rows mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerFunctionRegularAtPoint.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerFunctionRegularAtPoint.lean#L33-L54

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionRegularAtPoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkLoc
open GlobalTheory.Cartier.CartierDiv

theorem GlobalTheory.FlagAmple.PlkLoc.det_rows_mul {K : Type} [CommRing K] {n : ℕ} (T B : Matrix (Fin n) (Fin n) K) (i : Fin n)
    (hu : ∀ a b, a < b → T a b = 0) (e : Fin (i : ℕ) → Fin (n - 1 + 1)) :
    (Matrix.of fun l l' => what₂ (T * B) i l (e l')).det =
      (∏ a : Fin (i : ℕ), T (Fin.castLE i.2.le a) (Fin.castLE i.2.le a)) *
        (Matrix.of fun l l' => what₂ B i l (e l')).det := by sorry
