-- Prove2me | Theorems.hex_df.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_sum
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:52.550815+00:00
-- url     : https://prove2.me/theorems/df1ea2d8-e441-555b-99ff-decbc63befaf
-- title:
--   Rest C: jets Int sum
-- statement:
--   The Rest C construction uses the jets Int sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L189-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L189-L198

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]
variable {lam}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_sum {Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E)} {ι : Type*} (s : Finset ι)
    (F : ι → Ser) (h : ∀ i ∈ s, JetsInt D lam Y (F i)) : JetsInt D lam Y (∑ i ∈ s, F i) := by sorry
