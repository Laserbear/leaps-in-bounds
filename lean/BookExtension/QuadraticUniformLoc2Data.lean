import BookExtension.QuadraticUniformData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowUniformLoc2 : List (Cap × ℕ) := [
    (⟨1, 2, 47863274571⟩, 0x80b47fbd80288049802880497fd17fb6),
    (⟨1, 2, 210926955256⟩, 0x7c7c80217f7880057f78800580048026),
    (⟨1, 2, 78006462883⟩, 0x83847ff780a87fc180a87fc1801c8009),
    (⟨1, 2, 15435140225⟩, 0x8384801a80527fc080527fc080537fe2),
    (⟨1, 2, 6567741882⟩, 0x7c7c805f7fdd7ff27fdd7ff27fd08035),
    (⟨1, 2, 270483236⟩, 0x7db97fa47c7c81947c7c81947f4a7fbb),
    (⟨1, 2, 61102883717⟩, 0x83847fa38189800f8189800f7f957fcc),
    (⟨1, 2, 404552678⟩, 0x7d917fd27c7c80377c7c803781477fe5),
    (⟨1, 2, 313906454889⟩, 0x83847fbc81577fe981577fe97fee7fb7),
    (⟨1, 2, 666909492⟩, 0x83847e697dc7809e7dc7809e80e37fac),
    (⟨0, 2, 57343575031⟩, 0x82e180687cb47f4f83847f8d7f988057),
    (⟨1, 2, 122215591660⟩, 0x80047ff47f7480027f74800280378008),
    (⟨0, 2, 24599885780467⟩, 0x808c80037fde7ffc80217ffe7ffd7fff),
    (⟨0, 2, 382065314788⟩, 0x808c80178010801a802480317fe97fcf)]

def chunkUniformLoc20 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 2) rowUniformLoc2 x y z).lo)

def chunkUniformLoc21 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 2) rowUniformLoc2 x y z).mid)

def chunkUniformLoc22 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 2) rowUniformLoc2 x y z).hi)

end BookExtension.Flags
