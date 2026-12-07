from pathlib import Path
import shutil

HERE=Path(__file__).resolve().parent


def stage(work,native):
    del native
    src=work/"article"
    src.mkdir()
    article=HERE/"extract.rs"
    shutil.copyfile(article,src/article.name)
    lib=src/"lib.rs"
    lib.write_text("pub mod extract;\n")
    return lib,[HERE/"stage.py",article]
