-- Prove2me | Theorems.hex_df.hex_bd.Thm_GlobalTheory_CompanionTheory_ReorderRev_prodIrr_append_middle
-- name    : GlobalTheory.CompanionTheory.ReorderRev.prodIrr_append_middle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:58:34.793582+00:00
-- url     : https://prove2.me/theorems/dfbd6879-9ced-5b26-b3e7-837ef4034a10
-- title:
--   Reorder Rev: prod Irr append middle
-- statement:
--   The Reorder Rev construction uses the prod Irr append middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L148-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L148-L165

import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReorderRev
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.ReorderRev.prodIrr_append_middle {p m m' s r q u : ℕ} (P : Fin p → IrrGL k) (Q : Fin m → IrrGL k)
    (Q' : Fin m' → IrrGL k) (S : Fin s → IrrGL k) (hr : ∑ i, (P i).1 = r) (hq : ∑ i, (Q i).1 = q)
    (hq' : ∑ i, (Q' i).1 = q) (hu : ∑ i, (S i).1 = u)
    (C : Nonempty ((prodIrr Q hq).Equiv (prodIrr Q' hq')))
    (h₁ : ∑ i, (Fin.append P (Fin.append Q S) i).1 = r + (q + u))
    (h₂ : ∑ i, (Fin.append P (Fin.append Q' S) i).1 = r + (q + u)) :
    Nonempty ((prodIrr (Fin.append P (Fin.append Q S)) h₁).Equiv
      (prodIrr (Fin.append P (Fin.append Q' S)) h₂)) := by sorry
