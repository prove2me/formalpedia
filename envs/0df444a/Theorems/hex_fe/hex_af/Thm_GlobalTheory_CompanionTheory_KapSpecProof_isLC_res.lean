-- Prove2me | Theorems.hex_fe.hex_af.Thm_GlobalTheory_CompanionTheory_KapSpecProof_isLC_res
-- name    : GlobalTheory.CompanionTheory.KapSpecProof.isLC_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:19.135815+00:00
-- url     : https://prove2.me/theorems/feafd60b-ae09-5fbf-ae97-cdceaaa43e2a
-- title:
--   Kap Spec Proof: is LC res
-- statement:
--   The Kap Spec Proof construction uses the is LC res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLCRes.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLCRes.lean#L96-L103

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_81.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLCRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapSpecProof
variable {R : Type} [CommRing R]
variable {q : ℕ} {i : ℤ}

theorem GlobalTheory.CompanionTheory.KapSpecProof.isLC_res {U V : Scheme.{0}} {ζ : Prim q Γ(U, ⊤)}
    {f : LocallyConstant U (ZMod q)} {x : Sec (tw q i) U} (hx : IsLC i ζ f x) (g : V ⟶ U) :
    IsLC i (primRes g ζ) (lcRes q g f) (Sec.res g x) := by sorry
