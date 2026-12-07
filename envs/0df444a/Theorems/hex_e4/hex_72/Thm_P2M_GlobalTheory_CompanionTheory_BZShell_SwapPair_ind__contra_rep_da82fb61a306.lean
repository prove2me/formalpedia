-- Prove2me | Theorems.hex_e4.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_rep_da82fb61a306
-- name    : P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_rep_da82fb61a306
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:10.546793+00:00
-- url     : https://prove2.me/theorems/e47244d8-e0bf-5f5e-8b72-d0ad6c7aa758
-- title:
--   P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra rep da82fb61a306: P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra rep da82fb61a306
-- statement:
--   The P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra rep da82fb61a306 construction uses the P2 M Global Theory Companion Theory BZShell Swap Pair ind  contra rep da82fb61a306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L50-L53

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_rep_da82fb61a306 (x y : IrrGL k) {N : ℕ} (h : x.1 + y.1 = N) :
    Nonempty ((ind₂ (stdSum h) (extTensor (contra x.rep) (contra y.rep))).Equiv
      (contra (ind₂ (stdSum h) (extTensor x.rep y.rep)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZShell».«SwapPair».«ind₂_contra_rep» := P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_rep_da82fb61a306
