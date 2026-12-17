-- Prove2me | Theorems.hex_fd.hex_0f.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_diagT_mem_iwGL__24f3206a557e
-- name    : P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_diagT_mem_iwGL__24f3206a557e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:54:13.581048+00:00
-- url     : https://prove2.me/theorems/fd0f3039-ede1-52b0-a21b-e26f3f7b5e0e
-- title:
--   P2 M Positivity Theory Rg Bc Archbc B B M4 diag T mem iw GL  24f3206a557e: P2 M Positivity Theory Rg Bc Archbc B B M4 diag T mem iw GL  24f3206a557e
-- statement:
--   The P2 M Positivity Theory Rg Bc Archbc B B M4 diag T mem iw GL  24f3206a557e construction uses the P2 M Positivity Theory Rg Bc Archbc B B M4 diag T mem iw GL  24f3206a557e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/OrdLEqNegLog.lean#L134-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/OrdLEqNegLog.lean#L134-L149

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_d2.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_Hilbert90NormOneUnitsOfUnrOfNotSplit
import Definitions.hex_ef.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteriaStatement
import Definitions.hex_90.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightExponentStrictlyAntitoneStatement
import Definitions.hex_dc.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactsStatement
import Definitions.hex_fb.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriOrbitalSupportStatement
import Definitions.hex_0a.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_OrdLEqNegLog
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.CuspRep
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_diagT_mem_iwGL__24f3206a557e (w : Pl E) (n : ℕ) (s : Fin n → (w.adicCompletion E)ˣ)
    (hs : ∀ i, Valued.v (s i : w.adicCompletion E) = 1) : GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) s ∈ iwGL n w := by sorry

alias «PositivityTheory».«Rg».«Bc».«ArchbcB».«B».«M4».«diagT_mem_iwGL'» := P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_diagT_mem_iwGL__24f3206a557e
