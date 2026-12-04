-- Prove2me | Theorems.hex_f6.hex_ac.Thm_GlobalTheory_Vanishing_mulEDs_mulSecOn
-- name    : GlobalTheory.Vanishing.mulEDs_mulSecOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:05:29.464241+00:00
-- url     : https://prove2.me/theorems/f6acc679-8032-5da4-a8a3-b3340e896815
-- title:
--   Vanishing: mul EDs mul Sec On
-- statement:
--   The Vanishing construction uses the mul EDs mul Sec On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L630-L642
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuasiRegularAlongOfEtale.lean#L630-L642

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L A B : LB Y}
  (hL : L.IsLB) (hA : A.IsLB) (hB : B.IsLB) (s : Fin D → L.Sec)
variable (hS : Etale ((cutIdeal hL s).subschemeι ≫ p))
variable {n l : ℤ} {O : Y.Opens}
variable (e : (LB.div A (tw B L D)).Sec)
variable (he : SuppIn (nonzeroLocus e) (cutIdeal hL s))

theorem GlobalTheory.Vanishing.mulEDs_mulSecOn (w : L.Sec) (h : n + 1 = l) (g : sectionsOnClosedSubscheme p (tw B L n) (cutIdeal hL s)) :
    mulEDs K hL hA hB s hS l e he (mulSecOn hB hL w h g) =
      mulSecOn (isLB_tens K.isLB hA) hL w h (mulEDs K hL hA hB s hS n e he g) := by sorry
