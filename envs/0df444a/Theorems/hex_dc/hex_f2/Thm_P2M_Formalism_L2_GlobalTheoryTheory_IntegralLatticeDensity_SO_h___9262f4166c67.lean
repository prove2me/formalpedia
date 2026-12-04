-- Prove2me | Theorems.hex_dc.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h___9262f4166c67
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h___9262f4166c67
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:23:30.028151+00:00
-- url     : https://prove2.me/theorems/dcf2945f-7ef4-55b7-ad6e-14ae165f2876
-- title:
--   P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO h   9262f4166c67: P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO h   9262f4166c67
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO h   9262f4166c67 construction uses the P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO h   9262f4166c67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PStdOK.lean#L219-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PStdOK.lean#L219-L221

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)

theorem P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h___9262f4166c67 : (1 - cmTheta 1 D.host.d) * (B.ω₀ / 2) ∉ B.L.lattice := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«IntegralLatticeDensity».«SO».«hθ'» := P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h___9262f4166c67
