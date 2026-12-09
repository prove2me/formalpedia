-- Prove2me | Theorems.hex_dd.hex_e4.Thm_GlobalTheory_MajHarnack_schwarz_half
-- name    : GlobalTheory.MajHarnack.schwarz_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:46:28.823957+00:00
-- url     : https://prove2.me/theorems/dde41916-0c68-5a87-af37-4fd105a7a1b5
-- title:
--   Maj Harnack: schwarz half
-- statement:
--   The Maj Harnack construction uses the schwarz half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L10-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L10-L63

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack

theorem GlobalTheory.MajHarnack.schwarz_half {T R : ℝ} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f {w | T < w.im})
    (hb : ∀ z : ℂ, T < z.im → ‖f z‖ ≤ R) {w w' : ℂ} (hw : T < w.im) (hw' : T < w'.im)
    (h0 : f w = 0) :
    ‖f w'‖ ≤ R * ‖(w' - w) / (w' - conj w - 2 * T * I)‖ := by sorry
