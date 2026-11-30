-- Prove2me | Theorems.hex_ee.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThU_of_fd
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThU_of_fd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:34:46.307413+00:00
-- url     : https://prove2.me/theorems/ee5de1d6-8004-559f-8a85-fc7cffc5216c
-- title:
--   Integral Lattice Density: Link Th U of fd
-- statement:
--   The Integral Lattice Density construction uses the Link Th U of fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThU.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThU.lean#L105-L114

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThU_of_fd
    (hfd : ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
      ∀ N N' L L', admitted D N N' L L' →
        Countable (La D (tor0 D cc δ) (N := N) (N' := N') L L') ∧
        ∃ Fd : Set (VC D N N'), IsAddFundamentalDomain (La D (tor0 D cc δ) L L') Fd volume) :
    LinkThU := by sorry
