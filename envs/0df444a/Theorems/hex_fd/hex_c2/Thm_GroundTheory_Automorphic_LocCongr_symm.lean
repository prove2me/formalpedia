-- Prove2me | Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
-- name    : GroundTheory.Automorphic.LocCongr.symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:04:58.90854+00:00
-- url     : https://prove2.me/theorems/fdc25863-d53e-5c44-b302-58371509e5f8
-- title:
--   Loc Congr: symm
-- statement:
--   The Loc Congr construction uses the symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L55-L56

import Mathlib
import Definitions.hex_66.hex_2b.Def_GroundTheory_AutomorphicForms_HermitianValues
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra K R]

theorem GroundTheory.Automorphic.LocCongr.symm {H H' : Matrix ι ι E} (h : LocCongr K R H H') : LocCongr K R H' H := by sorry
