-- Prove2me | Theorems.hex_dd.hex_a7.Thm_Formalism_GradedWeylDivisibility_ldlat_linInd_field
-- name    : Formalism.GradedWeylDivisibility.ldlat_linInd_field
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:22:59.854795+00:00
-- url     : https://prove2.me/theorems/dda7dbff-4a4a-47be-ad2a-ad7396a6074a
-- title:
--   Graded Weyl Divisibility: ldlat lin Ind field
-- statement:
--   The Graded Weyl Divisibility construction uses the ldlat lin Ind field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LDlatLemmas.lean#L48-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LDlatLemmas.lean#L48-L67

import Definitions.hex_30.hex_c2.Def_Formalism_GradedWeylDivisibility_StatementD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.ldlat_linInd_field {F K : Type*} [Field F] [Field K] [Algebra F K] {σ ι : Type*}
    {v : ι → MvPolynomial σ F} (hv : LinearIndependent F v) :
    LinearIndependent K (fun i => map (algebraMap F K) (v i)) := by sorry
