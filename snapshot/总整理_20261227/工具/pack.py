import zipfile
from pathlib import Path
from hashlib import sha256
from lean_audit import ROOT, HOME, rel
from tempfile import NamedTemporaryFile

def digest(f):
    h=sha256()
    for b in iter(lambda:f.read(1<<20),b''):
        h.update(b)
    return h.hexdigest()
def hashfile(p):
    with p.open('rb') as f:return digest(f)
def build():
    assert __debug__
    folder=HOME/'交付'
    folder.mkdir(exist_ok=True)
    path=folder/'A177356_H1_完整归档_20261227.zip'
    assert (HOME/'核查/交付核对.md').is_file()
    assert (ROOT/'研究资料/全局研究/pause_replay.flag').exists()
    files={ROOT.name+'/'+rel(p):p for p in sorted(ROOT.rglob('*')) if p.is_file() and '.git' not in p.parts and folder not in p.parents}
    assert all(not f.is_symlink()for f in files.values())
    orig=sum(HOME not in f.parents for f in files.values())
    assert orig==1988 and len(files)>orig
    print('Files',len(files),'source',orig,flush=True)
    with NamedTemporaryFile(dir=folder,delete=False,suffix='.partial')as f:tmp=Path(f.name)
    with zipfile.ZipFile(tmp,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6)as z:
        for n,f in files.items():
            z.write(f,n,compress_type=zipfile.ZIP_STORED if f.suffix.lower() in ['.zip','.png','.pdf','.npz']else zipfile.ZIP_DEFLATED)
    print('Compressed',tmp.stat().st_size,flush=True)
    with zipfile.ZipFile(tmp,'r')as z:
        assert z.testzip() is None
        assert z.namelist()==list(files)
        entries=[]
        for n,f in files.items():
            with z.open(n)as inp:a=digest(inp)
            assert a==hashfile(f),n
            entries.append(a+'  '+n)
    d=hashfile(tmp)
    tmp.replace(path)
    (folder/(path.name+'.sha256')).write_text(d+'  '+path.name+'\n',encoding='utf8')
    (folder/'逐件校验.sha256').write_text('\n'.join(entries)+'\n',encoding='utf8')
    text=f"""A177356 H1 研究归档   2026-12-27

完整解压后，先打开 A177356_H1/总整理_20261227/全库检索.html，或从同目录 README.md 进入。
不需要运行任何研究程序。暂停标记和两个未完成计算的断点均已保留。
H1 尚未解决。形式化、纸笔研究与计算证据的范围见第 07 章。

压缩包    {path.name}
总字节    {path.stat().st_size:,}
SHA-256   {d}

归档内有 {len(files):,} 个文件，含项目原件 {orig:,} 个、本次整理与核查文件 {len(files)-orig:,} 个。
8 个旧压缩包各按原有字节在包内保留，其 641 个内部条目已另在档案中编目。
仅排除 .git 和总整理目录下的交付子目录，避免把压缩包本身递归装入。
逐件校验.sha256 以解压位置为基准，逐条列出文件内容校验值。中文路径请按 UTF-8 读取。
打包后已完整检查 ZIP 的 CRC，并对每个解压内容与原件逐一比较 SHA-256，全部一致。
"""
    (folder/'归档校验说明.txt').write_text(text,encoding='utf-8-sig')
    print(text,flush=True)
if __name__=='__main__':build()
