-- Prove2me | Theorems.hex_e6.hex_72.Thm_Formalism_L2_Col_DetChrL_muDetOfLoc_of_leaves
-- name    : Formalism.L2.Col.DetChrL.muDetOfLoc_of_leaves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:22:01.30681+00:00
-- url     : https://prove2.me/theorems/e672a0ab-73d2-5a09-8a8c-a69187115ddf
-- title:
--   Det Chr L: mu Det Of Loc of leaves
-- statement:
--   The Det Chr L construction uses the mu Det Of Loc of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrJoint.lean#L207-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrJoint.lean#L207-L210

import Mathlib
import Definitions.hex_b5.hex_f6.Def_Formalism_LocalToGlobal_Columns_DetChrLeaves
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrL
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.DetChrL.muDetOfLoc_of_leaves (h1 : HilbertNinetyDeterminant) (h3 : DetAtP) (h2 : CharFactor) : MuDetOfLoc := by sorry
