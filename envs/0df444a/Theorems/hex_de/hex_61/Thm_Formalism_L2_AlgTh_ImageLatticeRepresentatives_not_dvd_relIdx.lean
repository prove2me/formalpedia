-- Prove2me | Theorems.hex_de.hex_61.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_not_dvd_relIdx
-- name    : Formalism.L2.AlgTh.ImageLatticeRepresentatives.not_dvd_relIdx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:26:19.526864+00:00
-- url     : https://prove2.me/theorems/de61897a-0dfe-5e9e-a8df-e0e4b5b23a83
-- title:
--   Image Lattice Representatives: not dvd rel Idx
-- statement:
--   The Image Lattice Representatives construction uses the not dvd rel Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormInter.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormInter.lean#L50-L67

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {V : Type} [AddCommGroup V]

theorem Formalism.L2.AlgTh.ImageLatticeRepresentatives.not_dvd_relIdx {A B C : AddSubgroup V} (p : ℕ) [hp : Fact p.Prime]
    (hAB : ¬ p ∣ relIdx A B) (hBC : ¬ p ∣ relIdx B C) (hAC : relIdx A C ≠ 0) : ¬ p ∣ relIdx A C := by sorry
