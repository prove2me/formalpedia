-- Prove2me | Theorems.hex_ea.hex_3c.Thm_P2M_GlobalTheory_CovHt_Link_ApxAlg_divOf_nsmul__56813259bb22
-- name    : P2M_GlobalTheory_CovHt_Link_ApxAlg_divOf_nsmul__56813259bb22
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:38:39.698254+00:00
-- url     : https://prove2.me/theorems/ea3c51be-e812-5c24-b598-d1e745320045
-- title:
--   P2 M Global Theory Cov Ht Link Apx Alg div Of nsmul  56813259bb22: P2 M Global Theory Cov Ht Link Apx Alg div Of nsmul  56813259bb22
-- statement:
--   The P2 M Global Theory Cov Ht Link Apx Alg div Of nsmul  56813259bb22 construction uses the P2 M Global Theory Cov Ht Link Apx Alg div Of nsmul  56813259bb22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L141-L143

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApxAlg
open AlgebraicGeometry
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem P2M_GlobalTheory_CovHt_Link_ApxAlg_divOf_nsmul__56813259bb22 (Φ : s.Flag) (k : s.Comp) (e : Letter S.Dw → ℤ) (t : ℕ) :
    divOf (Φ.C k) (t • e) = t • divOf (Φ.C k) e := by sorry

alias «GlobalTheory».«CovHt».«Link».«ApxAlg».«divOf_nsmul'» := P2M_GlobalTheory_CovHt_Link_ApxAlg_divOf_nsmul__56813259bb22
