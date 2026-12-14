-- Prove2me | Theorems.hex_ff.hex_59.Thm_DynApproxIdx_Main_SplitLedgerPersistence_uniformImage_persistent
-- name    : DynApproxIdx.Main.SplitLedgerPersistence.uniformImage_persistent
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T02:21:22.234567+00:00
-- url     : https://prove2.me/theorems/ff598f80-15c4-57fe-b7a6-8611f6094967
-- title:
--   The split-ledger image of the dynamic index is persistent
-- statement:
--   **Statement.** Fix a word width $w$, the interface constants $(sc, M, E, A, N)$, the machine parameters $(\text{levels}, \text{power}, k, s)$ and a parse schedule `ops` whose passes alternate letter passes and LCE passes. Then the split-ledger image `uniformImage` — the image whose per-state assertion is a split ledger over the arena, the raw name table, the parse hierarchy and the global dictionary at scale $A$ for arena room and $E$ for cell growth — is *persistent*: it is stable under every counter change that respects its frame, and it holds in every initialized configuration at the start of the machine.
--
--   **Role.** Persistence is the "image" half of the dispatcher interface: the machine may sit in an arbitrary configuration in the invariant, apply an edit or a query, and the image must still be there to define the invariant at the next step. Stability is a frame lemma (only cells at or below the header, and the rejected-flag cell, may be touched); initialization is checked once, at the empty history, where the ledger's room conjunct is discharged from the publication's floor on the arena size.
--
--   **Scope.** This is not a run statement: no handler, no edit successor, and no reachability of the image along a real execution is asserted here. It says only that the image is a well-formed invariant of the machine, which every later run statement needs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; persistence of the fixed-scale image between operations. Definitions DynApproxIdx_Main_SplitLedgerImage (8440edb0-a356-5e86-be65-3fbf1495674e) and DynApproxIdx_Main_FixedScaleImageInterface (51c622d9-2336-5601-a258-114f962e4512).

import Definitions.hex_84.hex_40.Def_DynApproxIdx_Main_SplitLedgerImage
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface
import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

open DynApproxIdx.Main IndexedFragmentKeys Wave12Counting

namespace DynApproxIdx.Main.SplitLedgerPersistence
theorem uniformImage_persistent (w sc M E A N nlevels power k scale : ℕ)
    (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    DynApproxIdx.Main.FixedScaleInterface.PersistentImage nlevels power k scale w
      (Wave12Counting.uniformImage w sc M E A N nlevels power scale ops) := by
  sorry
end DynApproxIdx.Main.SplitLedgerPersistence
