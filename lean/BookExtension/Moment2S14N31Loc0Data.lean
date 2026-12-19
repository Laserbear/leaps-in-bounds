import BookExtension.RangeSum
import BookExtension.Atlas2L7

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowM2S14N31Loc0 : List (Cap × ℕ) := [
  (⟨3, 4, 17718⟩, 0x80c1801d801d7c49801d7c497c49744885d7819281927f5481927f547f547c4185d7819281927f5481927f547f547c4183cb880d880d8449880d844984497595),
  (⟨3, 4, 3692⟩, 0x75e978da78da7e8278da7e827e8283b774487cf27cf284717cf284718471867f74487cf27cf284717cf284718471867f7bc77edb7edb80f87edb80f880f87f59),
  (⟨3, 4, 9485⟩, 0x7bd77a407a407d497a407d497d497e8d7b477cf67cf67e647cf67e647e6480c57b477cf67cf67e647cf67e647e6480c57d228073807383198073831983198bb8),
  (⟨3, 4, 1164⟩, 0x783e79a179a17cbb79a17cbb7cbb7c4e7a9b805a805a8437805a843784377fbf7a9b805a805a8437805a843784377fbf8bb887ad87ad827987ad8279827976cc)]

def chunkM2S14N31Loc0 : ℕ → Packet :=
  thirdLine 5 E2_6 E2_7 (E2_5[0]?.getD []) (localSum 31 5 1 13 (get S2_5 0) rowM2S14N31Loc0)

end BookExtension.Flags
