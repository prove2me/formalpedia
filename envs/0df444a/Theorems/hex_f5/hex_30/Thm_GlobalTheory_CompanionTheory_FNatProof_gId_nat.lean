-- Prove2me | Theorems.hex_f5.hex_30.Thm_GlobalTheory_CompanionTheory_FNatProof_gId_nat
-- name    : GlobalTheory.CompanionTheory.FNatProof.gId_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:10.37115+00:00
-- url     : https://prove2.me/theorems/f530371a-c917-5c69-8fd7-eb3df9b93c4b
-- title:
--   FNat Proof: g Id nat
-- statement:
--   The FNat Proof construction uses the g Id nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeomPtGeomMap.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeomPtGeomMap.lean#L71-L75

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_7f.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeomPtGeomMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FNatProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.CompanionTheory.FNatProof.gId_nat (H : RIn l) (r : Roots l) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n : ℕ)
    {c c' : El M.P} (φ : c ⟶ c') :
    gId H r u hu n c' ≫ ((probe H r (𝟭 (El N.P) ⋙ CategoryOfElements.π _) n).S.map ((lcPull H r u hu n).G.map φ)).unop =
      ((probe H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n).S.map φ).unop ≫ gId H r u hu n c := by sorry
