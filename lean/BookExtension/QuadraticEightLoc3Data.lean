import BookExtension.QuadraticEightData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowEightLoc3 : List (Cap × ℕ) := [
    (⟨1, 2, 407981523112⟩, 0x80008000807880297f887fd780008000),
    (⟨1, 2, 29666306734⟩, 0x7f8880297fe880047fe880047fe18014),
    (⟨1, 2, 47996924308⟩, 0x80aa804e80447ff980447ff97fd4800a),
    (⟨1, 2, 352758159556⟩, 0x7f56802c7fde80067fde80067ff08011),
    (⟨1, 2, 2598465690⟩, 0x834a7ea083527f9083527f9081687ea9),
    (⟨1, 2, 6654979526⟩, 0x8000800080b480247f4c7fdc80008000),
    (⟨1, 2, 400524656992⟩, 0x7fec80647fec80047fec80047fec8009),
    (⟨1, 2, 19352914706⟩, 0x7e0c7f387fa2800d7fa2800d80098022),
    (⟨1, 2, 12193174464⟩, 0x7e2d80e87e0c80407e0c80407feb804a),
    (⟨1, 2, 4646394962⟩, 0x81f47fbc7ff37ffd7ff37ffd80047fff),
    (⟨1, 2, 89345689960⟩, 0x81f47ff580127ffa80127ffa80047ffa),
    (⟨1, 2, 113334229864⟩, 0x81f4805180467ff580467ff57ff27ff7),
    (⟨1, 2, 20746204652⟩, 0x80327e0c7ffe7ff27ffe7ff2809c7fcf)]

def chunkEightLoc30 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 3) rowEightLoc3 x y z).lo)

def chunkEightLoc31 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 3) rowEightLoc3 x y z).mid)

def chunkEightLoc32 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 3) rowEightLoc3 x y z).hi)

end BookExtension.Flags
