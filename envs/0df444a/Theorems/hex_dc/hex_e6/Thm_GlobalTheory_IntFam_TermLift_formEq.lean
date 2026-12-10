-- Prove2me | Theorems.hex_dc.hex_e6.Thm_GlobalTheory_IntFam_TermLift_formEq
-- name    : GlobalTheory.IntFam.TermLift.formEq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:11:12.157595+00:00
-- url     : https://prove2.me/theorems/dce69a64-79fa-50ea-812c-4f0ddc6aff19
-- title:
--   Term Lift: form Eq
-- statement:
--   The Term Lift construction uses the form Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeneratorCorrespondencePullback.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeneratorCorrespondencePullback.lean#L47-L54

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorCorrespondencePullback
import Theorems.hex_57.hex_7b.Thm_GlobalTheory_LevelExpansion_formEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam
noncomputable section
open GlobalTheory GlobalTheory.IntFam GlobalTheory.IntFam.TermLift
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)

theorem GlobalTheory.IntFam.TermLift.formEq (k : ℕ) (α mu : D.X) :
    FormEq (Sum.elim (fun i => (trB D mu).left ≫ D.famφB α i)
        (fun i => (gB D).left ≫ deltaφT D (α + k • mu) α (toUnit (𝟙_ _) ≫ D.c mu) i))
      (Sum.elim (DegPre.famε k) (DegPre.deltaε k)) (D.famφB (α + k • mu)) (DegPre.famε k) := by sorry
