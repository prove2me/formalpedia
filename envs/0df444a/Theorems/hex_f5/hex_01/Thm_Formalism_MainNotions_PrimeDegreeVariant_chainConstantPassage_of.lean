-- Prove2me | Theorems.hex_f5.hex_01.Thm_Formalism_MainNotions_PrimeDegreeVariant_chainConstantPassage_of
-- name    : Formalism.MainNotions.PrimeDegreeVariant.chainConstantPassage_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:57:04.051253+00:00
-- url     : https://prove2.me/theorems/f501aa8c-de9d-5f82-b3ba-fa06f724c88e
-- title:
--   Prime Degree Variant: chain Constant Passage of
-- statement:
--   The Prime Degree Variant construction uses the chain Constant Passage of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1432-L1442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1432-L1442

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}

theorem Formalism.MainNotions.PrimeDegreeVariant.chainConstantPassage_of (Y : Prov D X) (C : ℝ) (hc : IdempotentCentral D) (h1 : Conclusion1 Y) (he : ExponentBlockSplitting Y) (hT : adm1_alt Y)
    (hL : ChainConstantSmallLevelCond X) (hn : RowsExistSharp D) (hC : 0 ≤ C) : ChainConstantPassage D X C := by sorry
