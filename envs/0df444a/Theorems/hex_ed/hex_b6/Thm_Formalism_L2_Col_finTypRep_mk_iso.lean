-- Prove2me | Theorems.hex_ed.hex_b6.Thm_Formalism_L2_Col_finTypRep_mk_iso
-- name    : Formalism.L2.Col.finTypRep_mk_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:30:38.932129+00:00
-- url     : https://prove2.me/theorems/edb65313-ba44-55a9-bb1b-6c3ff6b93855
-- title:
--   Col: fin Typ Rep mk iso
-- statement:
--   The Col construction uses the fin Typ Rep mk iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtRowRep.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtRowRep.lean#L29-L31

import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_c7.hex_7d.Def_Formalism_LocalToGlobal_Columns_MtRowRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Col
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem Formalism.L2.Col.finTypRep_mk_iso {Occ : Set (NG.FinTyp L n)} (π : Occ) :
    (finTypRep Occ (Quotient.mk (finTypSetoid Occ) π)).Iso π.1 := by sorry
