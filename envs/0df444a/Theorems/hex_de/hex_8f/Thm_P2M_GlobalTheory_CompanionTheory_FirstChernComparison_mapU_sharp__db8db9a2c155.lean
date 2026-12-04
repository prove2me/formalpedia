-- Prove2me | Theorems.hex_de.hex_8f.Thm_P2M_GlobalTheory_CompanionTheory_FirstChernComparison_mapU_sharp__db8db9a2c155
-- name    : P2M_GlobalTheory_CompanionTheory_FirstChernComparison_mapU_sharp__db8db9a2c155
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:06.302352+00:00
-- url     : https://prove2.me/theorems/de8fb410-e912-5651-aa7e-eaed66f479f7
-- title:
--   P2 M Global Theory Companion Theory First Chern Comparison map U sharp  db8db9a2c155: P2 M Global Theory Companion Theory First Chern Comparison map U sharp  db8db9a2c155
-- statement:
--   The P2 M Global Theory Companion Theory First Chern Comparison map U sharp  db8db9a2c155 construction uses the P2 M Global Theory Companion Theory First Chern Comparison map U sharp  db8db9a2c155 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L140-L143

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X}

theorem P2M_GlobalTheory_CompanionTheory_FirstChernComparison_mapU_sharp__db8db9a2c155 {A A' : PAlg l} (f : A ⟶ A') (a : A.A) : mapU f (A.sharp a) = A'.sharp (PAlg.Hom.f f a) := by sorry

alias «GlobalTheory».«CompanionTheory».«FirstChernComparison».«mapU_sharp'» := P2M_GlobalTheory_CompanionTheory_FirstChernComparison_mapU_sharp__db8db9a2c155
