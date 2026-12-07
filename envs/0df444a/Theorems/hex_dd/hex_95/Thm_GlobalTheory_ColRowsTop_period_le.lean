-- Prove2me | Theorems.hex_dd.hex_95.Thm_GlobalTheory_ColRowsTop_period_le
-- name    : GlobalTheory.ColRowsTop.period_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:01:13.541403+00:00
-- url     : https://prove2.me/theorems/dd95739d-6224-5061-8a92-a850dd7c8402
-- title:
--   Col Rows Top: period le
-- statement:
--   The Col Rows Top construction uses the period le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IpAtNonnegOfDatFramed.lean#L87-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IpAtNonnegOfDatFramed.lean#L87-L100

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBoundsStatement
import Definitions.hex_d6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFrameOfPosDef
import Definitions.hex_6c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamFramedOfPos
import Definitions.hex_ef.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatFramedOfGramPosDef
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColsInIsometry
import Definitions.hex_63.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHtNumsOfKerSideLastSide
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeWordLocalConstantsStatement
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBound
import Definitions.hex_f7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodBoundLastLog
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBoundStatement
import Definitions.hex_c5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpAtNonnegOfDatFramed
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColRowsTop

theorem GlobalTheory.ColRowsTop.period_le (hL : GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.LastMapNorm) {X : Fields} (hX : X.Ok) {Pr : Primes X} (hPr : Pr.Ok) {R : Ranks}
    (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {Sg : Set ℕ} (mu : Tup X.F X.E X.K Sg) (hmu : mu = 1)
    (P : LevFam X.E X.K R.r Pr.vGs) (u : Pr.Word) (hI : ∀ τ, Br.Interlace (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ))
    (hS : ∀ τ, Br.SameShift (W.lamTrue u R.m τ) (W.sgTrue τ))
    (hP : (mtildeGSD W Ch sel mu P).Ok) (hE : (evGSD W Ch sel mu P u).Ok) (v : InfinitePlace X.K)
    (ψ : RowPt Pr R sel mu → Formalism.L2.DIV.VV X.K (W.lamTrue u R.m)) (F : RowPt Pr R sel mu → Formalism.L2.DIV.VV X.K W.sgTrue) :
    v (PtilFF W Ch sel mu P hP u ψ F) ^ 2 ≤
      Real.exp (lastLog W u) * ((evGSD W Ch sel mu P u).ipAt hE v ψ ψ).re * ((mtildeGSD W Ch sel mu P).ipAt hP v F F).re := by sorry
