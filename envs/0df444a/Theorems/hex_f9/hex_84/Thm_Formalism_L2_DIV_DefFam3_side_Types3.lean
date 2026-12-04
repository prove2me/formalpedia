-- Prove2me | Theorems.hex_f9.hex_84.Thm_Formalism_L2_DIV_DefFam3_side_Types3
-- name    : Formalism.L2.DIV.DefFam3.side_Types3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:26:00.892524+00:00
-- url     : https://prove2.me/theorems/f9846c74-e49a-5997-9e23-32636f8df24d
-- title:
--   Def Fam3: side Types3
-- statement:
--   The Def Fam3 construction uses the side Types3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L407-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L407-L413

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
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
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)

theorem Formalism.L2.DIV.DefFam3.side_Types3 {s : ℕ} (h : F3.Ok3 s) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F3.amb3) (hst : Zs.Stable)
    (hsep : F3.TypesSep3) (hsame : F3.SameTypes3 P ψ Zs) : (F3.side3 P ψ Zs).Types := by sorry
