-- Prove2me | Theorems.hex_e7.hex_12.Thm_Formalism_L2_KerInert_K2_tieChain_of_K
-- name    : Formalism.L2.KerInert.K2.tieChain_of_K
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:10:06.240151+00:00
-- url     : https://prove2.me/theorems/e712f9c1-dfa8-5c22-a6a1-0811aa309191
-- title:
--   K2: tie Chain of K
-- statement:
--   The K2 construction uses the tie Chain of K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelNonzeroUnit.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelNonzeroUnit.lean#L50-L51

import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K2
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.L2.KerInert.K2.tieChain_of_K {Y : Pend X} (R : RecSide X Y) (hC : TieChainK R) (hR : TieRat R) : TieChain R := by sorry
