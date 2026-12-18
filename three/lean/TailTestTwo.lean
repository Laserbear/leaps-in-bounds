import TailCosts

/-! Bisection certificate for the two inequality. -/
namespace BookAudit.Tail
open BookAudit.Kronecker
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def treeTwo : Tree := (.cut 0 2 (.cut 0 2 .leaf (.cut 0 2 .leaf (.cut 0 2 .leaf (.cut 0 2 (.cut 1 2 .leaf .leaf) .leaf)))) (.cut 0 2 (.cut 0 2 (.cut 0 2 (.cut 0 2 .leaf (.cut 0 1 .leaf (.cut 0 2 (.cut 0 2 .leaf .leaf) .leaf))) .leaf) .leaf) .leaf))

theorem verifiedTwo : verify .red testTwo treeTwo = true := by decide +kernel

end BookAudit.Tail
