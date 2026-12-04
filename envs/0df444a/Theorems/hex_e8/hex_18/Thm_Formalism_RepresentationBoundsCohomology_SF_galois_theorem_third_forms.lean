-- Prove2me | Theorems.hex_e8.hex_18.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_theorem_third_forms
-- name    : Formalism.RepresentationBoundsCohomology.SF.galois_theorem_third_forms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:35:21.588797+00:00
-- url     : https://prove2.me/theorems/e8186aaa-d2b9-58ab-b304-c56e5b33b3fd
-- title:
--   SF: galois theorem third forms
-- statement:
--   The SF construction uses the galois theorem third forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/GaloisTheoremThirdForms.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/GaloisTheoremThirdForms.lean#L19-L19

import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF

theorem Formalism.RepresentationBoundsCohomology.SF.galois_theorem_third_forms : GaloisTheoremThirdForm ∧ GaloisThirdWithExtension ∧ GaloisThirdWithGenerator := by sorry
