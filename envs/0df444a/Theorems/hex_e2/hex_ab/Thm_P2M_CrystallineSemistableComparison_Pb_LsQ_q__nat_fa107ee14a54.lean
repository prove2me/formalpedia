-- Prove2me | Theorems.hex_e2.hex_ab.Thm_P2M_CrystallineSemistableComparison_Pb_LsQ_q__nat_fa107ee14a54
-- name    : P2M_CrystallineSemistableComparison_Pb_LsQ_q__nat_fa107ee14a54
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:15.366703+00:00
-- url     : https://prove2.me/theorems/e2ab4015-4ab3-5fad-acc3-c10895a85729
-- title:
--   P2 M Crystalline Semistable Comparison Pb Ls Q q  nat fa107ee14a54: P2 M Crystalline Semistable Comparison Pb Ls Q q  nat fa107ee14a54
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Ls Q q  nat fa107ee14a54 construction uses the P2 M Crystalline Semistable Comparison Pb Ls Q q  nat fa107ee14a54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/Functor.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/Functor.lean#L67-L69

import Mathlib
import Definitions.hex_69.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_RedMk
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatThickeningQuotientStatement
import Definitions.hex_fd.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_Functor
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {F : B.Fn O} {ρ : O →+* k} {n : ℕ} (hn : n ≠ 0)

theorem P2M_CrystallineSemistableComparison_Pb_LsQ_q__nat_fa107ee14a54 {T T' : Thick (Wc.L l F ρ (n + 1))} (f : T ⟶ T') :
    qα hn T ≫ (Wc.redM l F ρ n).functor.map ((qF hn).map f) = f ≫ qα hn T' := by sorry

alias «CrystallineSemistableComparison».«Pb».«LsQ».«qα_nat» := P2M_CrystallineSemistableComparison_Pb_LsQ_q__nat_fa107ee14a54
