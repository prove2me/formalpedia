-- Prove2me | Theorems.hex_e9.hex_40.Thm_P2M_GlobalTheory_ThetaMove_split_of_conj_ne__2b1727c9e1b5
-- name    : P2M_GlobalTheory_ThetaMove_split_of_conj_ne__2b1727c9e1b5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:29:57.831444+00:00
-- url     : https://prove2.me/theorems/e94064bf-5f6b-52cc-af23-783bda6662e9
-- title:
--   P2 M Global Theory Theta Move split of conj ne  2b1727c9e1b5: P2 M Global Theory Theta Move split of conj ne  2b1727c9e1b5
-- statement:
--   The P2 M Global Theory Theta Move split of conj ne  2b1727c9e1b5 construction uses the P2 M Global Theory Theta Move split of conj ne  2b1727c9e1b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitOfConjPNe.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitOfConjPNe.lean#L12-L21

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory GlobalTheory.ThetaMove

theorem P2M_GlobalTheory_ThetaMove_split_of_conj_ne__2b1727c9e1b5 : ∀ (X : Fields) (P : HeightOneSpectrum (𝓞 X.E)) (v : HeightOneSpectrum (𝓞 X.F)),
    X.Ok → conjPrime₂ P ≠ P → P.asIdeal.under (𝓞 X.F) = v.asIdeal →
    Ideal.map (algebraMap (𝓞 X.F) (𝓞 X.E)) v.asIdeal = P.asIdeal * (conjPrime₂ P).asIdeal ∧
    ∀ Q : HeightOneSpectrum (𝓞 X.E), Q.asIdeal.under (𝓞 X.F) = v.asIdeal ↔ (Q = P ∨ Q = conjPrime₂ P) := by sorry

alias «GlobalTheory».«ThetaMove».«split_of_conj_ne₂» := P2M_GlobalTheory_ThetaMove_split_of_conj_ne__2b1727c9e1b5
