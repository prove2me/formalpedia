-- Prove2me | Theorems.hex_f8.hex_c8.Thm_PositivityTheory_Rg_Rsw_Kplug_FormalGroupLawNegation_lim_eq
-- name    : PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation.lim_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:37:42.305225+00:00
-- url     : https://prove2.me/theorems/f8c8e183-4102-5197-a8a9-235c0a5050e2
-- title:
--   Formal Group Law Negation: lim eq
-- statement:
--   The Formal Group Law Negation construction uses the lim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/LocalRepresentationSmoothness.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/LocalRepresentationSmoothness.lean#L15-L26

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_90.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_LocalRepresentationSmoothness
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Eis
open GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
open Filter Topology Set Metric
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation

theorem PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation.lim_eq {f F : ℂ → ℂ} {W : Set ℂ} {c w : ℂ} (hW : IsOpen W) (hw : w ∈ W) (hF : ContinuousOn F W)
    (he : ∀ u ∈ W, u ≠ c → f u = F u) : limUnder (𝓝[≠] w) f = F w := by sorry
