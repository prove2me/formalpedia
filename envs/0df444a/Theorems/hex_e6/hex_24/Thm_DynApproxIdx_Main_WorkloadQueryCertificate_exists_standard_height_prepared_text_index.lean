-- Prove2me | Theorems.hex_e6.hex_24.Thm_DynApproxIdx_Main_WorkloadQueryCertificate_exists_standard_height_prepared_text_index
-- name    : DynApproxIdx.Main.WorkloadQueryCertificate.exists_standard_height_prepared_text_index
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T02:04:58.27695+00:00
-- url     : https://prove2.me/theorems/e624c821-68d6-535e-9d11-7bb871990f97
-- title:
--   A prepared text index for every residual query at the standard height
-- statement:
--   **Statement.** Fix a scale $s \ge 1$ and a residual parameter $k \ge 1$, and let $\sigma$ be an edit/query sequence that is *restricted* in the paper's sense (at most $4s$ operations, letters below $s$, insertions and deletions only where the text allows them, no duplicate deletion position).
--
--   Then there is a single infinite parse schedule `ops` which alternates: pass $2j$ is a `runs` (letter) pass and pass $2j+1$ is a `pairs` (LCE) pass. For every query of $\sigma$ whose pattern $P$ is *residual*, i.e. $k < |P| \le |T|+k$ where $T$ is the current text, and for **every** level $v$, the persistent text-side data the query needs is inhabited: there exist a layer function $TL$, a finite vocabulary `names`, a row tree `tree` and a width function `widthOf` such that
--
--   * $TL$ is the compression path of $T$'s letters through the schedule and $TL(0) = T$ letter by letter;
--   * the schedule compresses the whole text to a single symbol at the standard height $\mathrm{levels}(0,s)$;
--   * `names` contains every symbol of the parsed text — and also every symbol of the parsed **pattern** $P$, so the row index and the pattern live in one vocabulary;
--   * `tree` is a sound measured sequence whose leaves are exactly the parse runs of the text at level $v$, and $widthOf$ is the spelled length.
--
--   These are exactly the eight fields of the published structure `IndexedQueryData.PreparedTextIndex`, plus the pattern-coverage conjunct; from them the platform's indexed reporting lemma yields an interval-correct, output-sensitive answer.
--
--   **Scope.** The row tree is a semantic witness — a canonical balanced 2-3 tree over the packed parse runs — not a claim that the machine's memory holds it. Native storage, the physical query body and the RAM cost are separate obligations and are not asserted here.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf (persistent per-level parse index consumed by the residual query); definitions DynApproxIdx_Main_IndexedQueryData_PreparedTextIndex (a015fb9d-bfa5-5ecb-b302-9634027e87ef), DynApproxIdx_Main_QuerySchedule_PassPrefix (05891e84-5837-5798-972f-e612104c4c87)

import Definitions.hex_05.hex_89.Def_DynApproxIdx_Main_QuerySchedule_PassPrefix
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Definitions.hex_a0.hex_15.Def_DynApproxIdx_Main_IndexedQueryData_PreparedTextIndex
import Definitions.hex_13.hex_7f.Def_DynApproxIdx_Main_NamedFragmentLCE

open DynApproxIdx.Main IndexedFragmentKeys MeasuredSequence IndexedQueryData
  QuerySchedule IndexedAnchorRows NamedFragmentLCE

namespace DynApproxIdx.Main.WorkloadQueryCertificate
theorem exists_standard_height_prepared_text_index {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      (∀ i κ P, σ[i]? = some (.qry κ P) → P.length ≤ (textAt σ i).length + k →
        ∀ v : ℕ, ∃ (TL : ℕ → List ParseSymbol) (names : List ParseSymbol)
          (tree : RowSeq) (widthOf : ParseSymbol → ℕ),
          IndexedQueryData.PreparedTextIndex P k
            (passPrefix ops (FixedScaleController.levels 0 s)) v (textAt σ i) TL names
            tree widthOf ∧
          (∀ a ∈ symbols (build (P.map ParseSymbol.letter)
            (passPrefix ops (FixedScaleController.levels 0 s))), a ∈ names)) := by
  sorry
end DynApproxIdx.Main.WorkloadQueryCertificate
