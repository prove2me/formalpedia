-- Prove2me | Theorems.hex_ff.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_linkAdmT_ofN
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_linkAdmT_ofN
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:11:58.589919+00:00
-- url     : https://prove2.me/theorems/ff1419a5-6168-5aa1-b330-aaab1768de4f
-- title:
--   Local Lattice Bases: rnd link Adm T of N
-- statement:
--   The Local Lattice Bases construction uses the rnd link Adm T of N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L275-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L275-L283

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_linkAdmT_ofN
    (h : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf →
      UpNat Tf ∧ DnNat Tf ∧ RUpLocM Tf ∧ RDnLocM Tf ∧ SplitAtT Tf.atT) :
    LinkAdmT := by sorry
