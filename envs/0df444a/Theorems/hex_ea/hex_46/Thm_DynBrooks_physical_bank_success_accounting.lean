-- Prove2me | Theorems.hex_ea.hex_46.Thm_DynBrooks_physical_bank_success_accounting
-- name    : DynBrooks.physical_bank_success_accounting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:10:53.673971+00:00
-- url     : https://prove2.me/theorems/ea46edcf-6336-5271-b6c4-4fe9fbea3b0e
-- title:
--   The two concrete sparse-bank programs meet all observability and resource bounds from their successful traces
-- statement:
--   For the two fixed physical insertion and erasure programs, semantic correctness and a logarithmic tick bound on in-capacity executions imply every externally observable input, output, coin, completion, resource, and capacity-failure guarantee of the compiler.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Direct instruction-level silence and trace analysis, the installed capacity guard, and the original compact arena space bound. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_a2.hex_ea.Def_DynBrooks_PhysicalBankSuccess

namespace DynBrooks

theorem physical_bank_success_accounting (hguard : InstalledBankGuardSpec) (hstorage : SharedBankStorageSpec)
    (R B : ℕ) (grow : Bool) (cert : PhysicalBankChanges.Successful R B grow) : PhysicalBankChanges.Executes R B grow := by sorry

end DynBrooks
