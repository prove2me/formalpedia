-- Prove2me | Theorems.hex_fb.hex_e5.Thm_GlobalTheory_MajHarnack_neg_le
-- name    : GlobalTheory.MajHarnack.neg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:45:54.580198+00:00
-- url     : https://prove2.me/theorems/fbe50588-1e57-5cf4-a316-249f6f4a2bef
-- title:
--   Maj Harnack: neg le
-- statement:
--   The Maj Harnack construction uses the neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L208-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L208-L279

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.MajHarnack.neg_le {T : ℝ} {x : ℂ → Frame X.Ψ r} (hd : DifferentiableOn ℂ x {w | T < w.im})
    (hx : ∀ w : ℂ, T < w.im → x w ∈ X.dom) {w w' : ℂ} (hw : T < w.im) (hw' : T < w'.im)
    (τ : X.Ψ) (c : Fin X.p0 → ℂ) (u : Fin r → ℂ) (hu : u = ∑ a, c a • X.colP (x w') τ a) :
    Real.sqrt (X.maj (x w) τ (u - X.ppos (x w) τ u)) ≤
      ‖(w' - w) / (w' - conj w - 2 * T * I)‖ * Real.sqrt (X.maj (x w) τ (X.ppos (x w) τ u)) := by sorry
