-- Prove2me | Theorems.hex_e2.hex_d5.Thm_Formalism_L2_DIV_FamIn_fam_comap
-- name    : Formalism.L2.DIV.FamIn.fam_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:16:21.460435+00:00
-- url     : https://prove2.me/theorems/e2d516a1-a882-5f93-a6d1-8d960f567a13
-- title:
--   Fam In: fam comap
-- statement:
--   The Fam In construction uses the fam comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L94-L94

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
open Formalism.L2.DIV.FamIn
variable {T T' : Type} {m : ℕ} (A : FamIn K G Pl0 T m)

theorem Formalism.L2.DIV.FamIn.fam_comap (f : T' → T) (μ0' : T') : (A.comap f μ0').fam = A.fam.comap f μ0' := by sorry
